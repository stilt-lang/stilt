#!/usr/bin/env python3
"""Check that Lean compiles every file of the model.

`reached.py FORMAL` follows the imports from `Stilt.lean` and from the roots of the programs,
`Main.lean`, `SyntaxMain.lean` and `MutantsMain.lean`, and fails when a file of `Stilt/` isn't reached:
`lake build` leaves such a file out without a word, so nothing would check its proofs. It also
fails when `Stilt.lean` imports a module that another of its imports brings in, so that the file
stays a list of the model's ends.
"""

import re
import subprocess
import sys
from pathlib import Path

ROOTS = ["Stilt", "Main", "SyntaxMain", "MutantsMain"]


def main() -> None:
    formal = Path(sys.argv[1])
    imports: dict[str, list[str]] = {}

    def direct(module: str) -> list[str]:
        if module not in imports:
            file = formal / (module.replace(".", "/") + ".lean")
            text = file.read_text() if file.exists() else ""
            imports[module] = re.findall(r"^import (\S+)", text, re.M)
        return imports[module]

    def reached(starts: list[str]) -> set[str]:
        seen: set[str] = set()
        left = list(starts)
        while left:
            module = left.pop()
            if module not in seen:
                seen.add(module)
                left += direct(module)
        return seen

    tracked = subprocess.run(
        ["git", "ls-files", "--", "Stilt"], cwd=formal, capture_output=True, text=True, check=True
    ).stdout.split()
    modules = {f.removesuffix(".lean").replace("/", ".") for f in tracked if f.endswith(".lean")}
    lost = sorted(modules - reached(ROOTS))
    top = direct("Stilt")
    below = reached([m for t in top for m in direct(t)])
    twice = [m for m in top if m in below]
    for module in lost:
        print(f"ERROR no root of the model imports {module}, so nothing checks it")
    for module in twice:
        print(f"ERROR Stilt.lean imports {module}, which another of its imports brings in")
    if lost or twice:
        sys.exit(1)


if __name__ == "__main__":
    main()
