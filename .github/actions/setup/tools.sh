#!/usr/bin/env bash
# Installs what the justfile's recipes need, each at a pinned version: opam and the switch, just,
# uv, the clang of release builds, and the Rust toolchain. A runner does this only when the cache
# holds no copy made by this file (action.yml), so it may take minutes, and it installs no package
# of the system: a slow mirror once held a job for 40 minutes.
set -euo pipefail

tools=$HOME/.stilt-tools
rm -rf "$tools" _opam
mkdir -p "$tools/bin" "$tools/clang"

case "$(uname -s)-$(uname -m)" in
    Linux-x86_64)
        host=x86_64-linux
        opam=x86_64-linux:b533d393a6967150d6ef41cb3d71e147e93ecbabeb59e921aa412c0ae79ebe3d
        just=x86_64-unknown-linux-musl:c8f0c3c43a4ad4061857a491dce23427f2828f24cff2ebb6dd8d8024ba79a131
        uv=x86_64-unknown-linux-gnu:5ef099434875a9c9178db4c6d058b829f9b0619aaf9258ee38dec848acc216b9
        ;;
    Linux-aarch64)
        host=aarch64-linux
        opam=arm64-linux:8b24ef2f3f44a31763f54878454fb52afa1f2db7e00abed58b8d4e7ee7e290a6
        just=aarch64-unknown-linux-musl:0f87f3faa0b6de4316e75e599543d9011476299702015191ad085870466125ca
        uv=aarch64-unknown-linux-gnu:8c02faed8eca1fba99194a9ee56c4795ff78d894bb28559cc2898257d7a88fef
        ;;
    Darwin-arm64)
        host=aarch64-macos
        opam=arm64-macos:3e7f67bda3ba0bf72f597917b17dc337ed5a1bd48224df8b747bb35ce05c569e
        just=aarch64-apple-darwin:e106705404a9d8a6309378437503bc32d5e81c60afb194996ea8079f0936debd
        uv=aarch64-apple-darwin:9f29a3f22aff771cb5695eb5e3f77e359177e6d09ea0278b0aa3928ec6b63fb1
        ;;
    *) echo "::error::no pinned tools for $(uname -s) on $(uname -m)"; exit 1 ;;
esac

# Downloads $1 to $2, whose SHA-256 digest is $3. GitHub refuses some downloads with a 403, which
# curl only retries when told to retry every error.
fetch() {
    curl -fsSL --retry 6 --retry-all-errors --connect-timeout 20 --max-time 300 "$1" -o "$2"
    echo "$3  $2" | shasum -a 256 -c -
}

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

fetch "https://github.com/ocaml/opam/releases/download/2.6.1/opam-2.6.1-${opam%%:*}" \
    "$tools/bin/opam" "${opam#*:}"
chmod +x "$tools/bin/opam"
fetch "https://github.com/casey/just/releases/download/1.60.0/just-1.60.0-${just%%:*}.tar.gz" \
    "$work/just.tar.gz" "${just#*:}"
tar -xzf "$work/just.tar.gz" -C "$tools/bin" just
fetch "https://github.com/astral-sh/uv/releases/download/0.14.0/uv-${uv%%:*}.tar.gz" \
    "$work/uv.tar.gz" "${uv#*:}"
tar -xzf "$work/uv.tar.gz" -C "$tools/bin" --strip-components 1

# The clang of the release toolchains, at the digest toolchains.txt gives it.
read -r _ url digest < <(grep "^$host " compiler/stilt-cli/src/release/toolchains.txt)
fetch "$url" "$work/clang.tar.gz" "$digest"
tar -xzf "$work/clang.tar.gz" -C "$tools/clang"

rustup show active-toolchain || rustup toolchain install

# As `just setup` makes it. The runner is thrown away, so opam's sandbox, which needs a package of
# the system, protects nothing here.
export PATH="$tools/bin:$PATH"
opam init --bare --disable-sandboxing --no-setup --yes
opam switch create . 5.5.2 --deps-only --with-test --with-dev-setup --yes
opam clean --all-switches --download-cache --logs --switch-cleanup --yes
# What only an editor or a reader needs stays out of the cache.
find _opam \( -name '*.cmt' -o -name '*.cmti' \) -delete
rm -rf _opam/doc _opam/man
