"""The box that generated code is compiled and run in.

A box is one folder. What runs in it can write only there, can read only there and in the
toolchains, can't reach the network, and starts no program outside them. It ends at its time limit,
or when it holds too much memory. macOS confines it with `sandbox-exec`, and Linux with `bwrap`.
Where neither is there, a box refuses to run anything.
"""

import os
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

MEMORY = 2 * 1024**3
FILE_SIZE = 256 * 1024**2
MOST_OUTPUT = 1024**2
# What every tool may read: the system, and the compilers that it holds.
SYSTEM = {
    "darwin": ["/usr", "/bin", "/System", "/Library", "/opt/homebrew", "/private/etc",
               "/private/var/db", "/private/var/select", "/Applications/Xcode.app"],
    "linux": ["/usr", "/bin", "/lib", "/lib64", "/etc", "/opt"],
}
# What every tool may start on macOS, besides itself: the linker of rustc.
LINKERS = ["/Applications/Xcode.app/Contents/Developer/Toolchains", "/Library/Developer/CommandLineTools"]


class NoBox(RuntimeError):
    """This machine has nothing to confine a program with."""


@dataclass(frozen=True)
class Ran:
    """How a program ended. `stopped` says why the box ended it, if it did."""

    status: int
    out: str
    err: str
    seconds: float
    stopped: str | None = None


def confined() -> str | None:
    """The program that confines others on this machine."""
    return shutil.which("sandbox-exec" if sys.platform == "darwin" else "bwrap")


def toolchains() -> list[Path]:
    """The folders and files outside the system that the toolchains live in."""
    from .languages import LANGUAGES

    return [path for language in LANGUAGES.values() if not language.available()
            for path in language.places()]


def profile(folder: Path, places: Sequence[Path], forks: bool) -> str:
    """The rules of `sandbox-exec`: nothing is allowed but what they name."""
    def rules(paths: Sequence[Path | str]) -> str:
        return " ".join(f'(subpath "{p}")' for p in paths)

    return f"""(version 1)
(deny default)
(import "system.sb")
{"(allow process-fork)" if forks else ""}
(allow sysctl-read)
(allow signal (target same-sandbox))
(allow file-read-metadata)
(allow file-read* (literal "/") (literal "/dev/null") (literal "/dev/urandom") (literal "/dev/random"))
(allow file-read* {rules([*SYSTEM["darwin"], *places, folder])})
(allow file-write* (literal "/dev/null") {rules([folder])})
(allow process-exec* {rules([*LINKERS, *places, folder])})
(deny network*)
(deny mach-lookup)
"""


class Box:
    """A folder for one solution, deleted when the `with` block ends."""

    def __init__(self, places: Sequence[Path] | None = None):
        self.confine = confined()
        if not self.confine:
            raise NoBox("nothing here confines generated code: install `bwrap`, or use macOS")
        self.places = [Path(p).resolve() for p in (toolchains() if places is None else places)]
        self.root = Path(tempfile.mkdtemp(prefix="stilt-study-")).resolve()
        self.path = self.root / "work"
        for folder in (self.path, self.path / "tmp", self.path / "home"):
            folder.mkdir()
        for forks in (False, True):
            self.rules(forks).write_text(profile(self.path, self.places, forks))

    def __enter__(self) -> "Box":
        return self

    def __exit__(self, *_: object) -> None:
        shutil.rmtree(self.root, ignore_errors=True)

    def rules(self, forks: bool) -> Path:
        return self.root / ("compiler.sb" if forks else "program.sb")

    def write(self, name: str, text: str) -> Path:
        """Writes a file of the box. A link that a program left there isn't followed."""
        path = self.inside(name)
        if path.is_symlink() or path.exists():
            path.unlink()
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def read(self, name: str) -> str:
        return self.inside(name).read_text()

    def inside(self, name: str) -> Path:
        path = self.path / name
        if not path.parent.resolve().is_relative_to(self.path):
            raise ValueError(f"`{name}` is outside the box")
        return path

    def fresh(self, name: str) -> str:
        """An empty folder of the box."""
        path = self.inside(name)
        shutil.rmtree(path, ignore_errors=True)
        path.mkdir()
        return name

    def without_engine(self) -> None:
        """Keeps `stilt` from starting an engine, which would outlive the command.

        A plain file stands where the folder of the engines' sockets would be, so each command runs
        in its own process.
        """
        path = self.path / "tmp" / f"stilt-{os.getuid()}"
        if not path.is_file():
            path.write_text("")

    def command(self, folder: Path, forks: bool) -> list[str]:
        if sys.platform == "darwin":
            return [self.confine, "-f", str(self.rules(forks))]
        binds = [str(p) for p in [*SYSTEM["linux"], *self.places] if Path(p).exists()]
        return [self.confine, "--unshare-all", "--die-with-parent", "--new-session",
                *(arg for p in binds for arg in ("--ro-bind", p, p)),
                "--dev", "/dev", "--proc", "/proc", "--bind", str(self.path), str(self.path),
                "--chdir", str(folder)]

    def run(self, command: Sequence[object], *, seconds: float, stdin: str = "", folder: str = ".",
            env: dict[str, str] | None = None, forks: bool = False) -> Ran:
        """Runs `command` in the box, and kills its group when it ends.

        Only a compiler that starts a linker gets `forks`. A solution starts no process, so none
        can leave the group and outlive it.
        """
        where = self.path / folder
        given = {"PATH": "/usr/bin:/bin", "HOME": str(self.path / "home"), "LANG": "C.UTF-8",
                 "TMPDIR": str(self.path / "tmp"), "PYTHONDONTWRITEBYTECODE": "1", "NO_COLOR": "1"}
        started = time.monotonic()
        with tempfile.TemporaryFile(dir=self.root) as out, tempfile.TemporaryFile(dir=self.root) as err:
            process = subprocess.Popen(
                [*self.command(where, forks), *map(str, command)], cwd=where, env={**given, **(env or {})},
                stdin=subprocess.PIPE, stdout=out, stderr=err, start_new_session=True, preexec_fn=limits,
            )
            feeder = threading.Thread(target=feed, args=(process, stdin), daemon=True)
            feeder.start()
            stopped = watch(process, started + seconds, seconds)
            kill(process)
            status = process.wait()
            feeder.join(timeout=1)
            return Ran(status, text(out), text(err), time.monotonic() - started, stopped)


def limits() -> None:
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_FSIZE, (FILE_SIZE, FILE_SIZE))


def feed(process: subprocess.Popen, stdin: str) -> None:
    try:
        process.stdin.write(stdin.encode())
        process.stdin.close()
    except OSError:
        pass  # The program ended without reading all of its input.


def watch(process: subprocess.Popen, deadline: float, seconds: float) -> str | None:
    """Waits for the end of `process`, and says why it must stop if it must."""
    pause, checked = 0.005, time.monotonic()
    while process.poll() is None:
        now = time.monotonic()
        if now > deadline:
            return f"stopped: it ran for more than {seconds:g} seconds"
        if now - checked > 0.25:
            checked = now
            if held(process.pid) > MEMORY:
                return f"stopped: it held more than {MEMORY // 1024**2} MB of memory"
        time.sleep(pause)
        pause = min(pause * 1.5, 0.05)
    return None


def held(group: int) -> int:
    """The bytes of memory that the processes of `group` hold."""
    listed = subprocess.run(["ps", "-A", "-o", "pgid=,rss="], capture_output=True, text=True).stdout
    rows = (line.split() for line in listed.splitlines())
    return 1024 * sum(int(row[1]) for row in rows if len(row) == 2 and int(row[0]) == group)


def kill(process: subprocess.Popen) -> None:
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass  # Every process of the group has ended.


def text(file: object) -> str:
    file.seek(0)
    return file.read(MOST_OUTPUT).decode(errors="replace")
