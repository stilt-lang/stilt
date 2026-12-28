//! `stilt build --lib --shared` (c.shared-library): the library's members, their names renamed as
//! a static library's are (c.library-names), linked by the toolchain's linker into
//! `libNAME.dylib` on macOS, against a stub of `libSystem` as an executable is ([`crate::stub`]),
//! or `libNAME.so` on Linux, with the toolchain's unwinder, whose C library the loader finds. What the exported functions reach
//! is all it holds, and their names are all it exports.

use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

use stilt_codegen_clif::Target;

use crate::link::{part, toolchain};

/// Links the archive `library` into the shared library `NAME` of `dir` that
/// exports `exports` alone.
pub(super) fn write(
    library: &[u8],
    exports: &[String],
    (target, named): (Target, Option<&Path>),
    (dir, name): (&Path, &str),
) -> Result<(), String> {
    let toolchain = toolchain(named)?;
    let lld = part(&toolchain, "bin/rust-lld")?;
    let scratch = std::env::temp_dir().join(format!("stilt-shared-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&scratch)
        .map_err(|e| format!("cannot write {}: {e}", scratch.display()))?;
    let linked = link(
        (&lld, &toolchain),
        library,
        exports,
        (target, &scratch),
        (dir, name),
    );
    let _ = std::fs::remove_dir_all(&scratch);
    linked
}

fn link(
    (lld, toolchain): (&Path, &Path),
    library: &[u8],
    exports: &[String],
    (target, scratch): (Target, &Path),
    (dir, name): (&Path, &str),
) -> Result<(), String> {
    let archive = written(&scratch.join(format!("lib{name}.a")), library)?;
    let mut command = Command::new(lld);
    let output = match target {
        Target::Aarch64Macos => {
            macos(&mut command, (library, &archive), exports, (scratch, name))?;
            dir.join(format!("lib{name}.dylib"))
        }
        Target::X86_64Linux | Target::Aarch64Linux => {
            let unwinder = part(&toolchain.join(target.name()), "libunwind.a")?;
            let files = (archive.as_path(), unwinder.as_path());
            linux(&mut command, (target, files), exports, (scratch, name))?;
            dir.join(format!("lib{name}.so"))
        }
        Target::Wasm32Wasip1 => return Err(NO_LIBRARY.to_owned()),
    };
    let linked = command
        .arg("-o")
        .arg(&output)
        .output()
        .map_err(|e| format!("cannot run the linker, {}: {e}", lld.display()))?;
    if linked.status.success() {
        Ok(())
    } else {
        Err(format!(
            "the linker failed:\n{}",
            String::from_utf8_lossy(&linked.stderr).trim_end()
        ))
    }
}

/// Why `wasm32-wasip1` builds no shared library.
pub(crate) const NO_LIBRARY: &str =
    "a `wasm32-wasip1` module loads no library, so `--shared` can't build for it";

/// The arguments of a macOS link of the archive `library`, written to `archive`, with a stub of
/// `libSystem` written to `scratch`.
fn macos(
    command: &mut Command,
    (library, archive): (&[u8], &Path),
    exports: &[String],
    (scratch, name): (&Path, &str),
) -> Result<(), String> {
    let symbols = crate::stub::system_symbols(&[], library)?;
    let text = crate::stub::lib_system(&symbols);
    let stub = written(&scratch.join("libSystem.tbd"), text.as_bytes())?;
    command
        .args(["-flavor", "darwin", "-arch", "arm64"])
        .args(["-platform_version", "macos", "11.0.0", "11.0.0"])
        // No debug map: it would name the scratch archive, which goes after the link, and the
        // library would differ from build to build (builds.same-bytes).
        .args(["-dylib", "-dead_strip", "-S", "-install_name"])
        .arg(format!("@rpath/lib{name}.dylib"));
    for e in exports {
        command.args(["-exported_symbol", &format!("_{e}"), "-u", &format!("_{e}")]);
    }
    command.arg(archive).arg(stub);
    Ok(())
}

/// The arguments of a Linux link of `archive` and the runtime's unwinder, which a C program
/// needn't load, exporting `exports` alone through a version script written to `scratch`.
fn linux(
    command: &mut Command,
    (target, (archive, unwinder)): (Target, (&Path, &Path)),
    exports: &[String],
    (scratch, name): (&Path, &str),
) -> Result<(), String> {
    let globals = exports.iter().fold(String::new(), |mut s, e| {
        let _ = write!(s, "{e}; ");
        s
    });
    let script = format!("{{ global: {globals}local: *; }};\n");
    let script = written(&scratch.join("exports.map"), script.as_bytes())?;
    let emulation = crate::link::emulation(target);
    command
        .args(["-flavor", "gnu", "-m", emulation, "-shared"])
        .args(["--gc-sections", "--eh-frame-hdr", "-z", "noexecstack"])
        .arg(format!("-soname=lib{name}.so"))
        .arg(format!("--version-script={}", script.display()));
    for e in exports {
        command.args(["-u", e]);
    }
    command.arg(archive).arg(unwinder);
    Ok(())
}

fn written(path: &Path, bytes: &[u8]) -> Result<PathBuf, String> {
    std::fs::write(path, bytes).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    Ok(path.to_path_buf())
}
