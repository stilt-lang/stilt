# Package names in a registry

Stilt has no package registry. Dependencies come from git repositories and local paths ([packages.dependencies](../../reference/04-programs.md#packages.dependencies)), and that is enough to publish and pin a package. This section says how packages are named if a registry is built, so that nothing done before then has to be undone. The rules that a registry needs would come as an RFC.

## The name is `owner/name`

A package in the registry is named by its owner and its name, as `ada/json`. There is no package without an owner, and no way to reserve a bare name.

A dependency's entry has the package's name as its key already, and that must be the name that the package gives itself ([packages.dependency-names](../../reference/04-programs.md#packages.dependency-names)). So the entry only has to add the owner:

```toml
[dependencies]
json = { owner = "ada", version = "1.4.0", hash = "b3:9f2c…" }
```

The package says the same in its own manifest:

```toml
[package]
name = "json"
owner = "ada"
edition = "2027"
```

`ada/json` is how people, messages and web pages write the name. It isn't a value of `from`, because `from = "ada/json"` means something today: the repository `json` on the host `ada`, as on a company's network. The key `owner` is a malformed manifest today (E0600), so adding it changes no manifest.

An owner's name holds lower-case letters, digits and `-`. It is given once and never given to anyone else, even when its owner leaves.

## Why not one flat list of names

- **Short names run out, and are taken by whoever comes first.** The first package named `json` isn't always the best one, and its name says that it is.
- **Models invent package names, and attackers register them.** In a flat list, registering an invented name is enough. With owners, an attacker needs an owner that the model also invents. The owner in the manifest is what a reviewer reads.
- **Adding owners later is slow.** Rust accepted a form of namespaces for crates.io ([RFC 3243](https://rust-lang.github.io/rfcs/3243-packages-as-optional-namespaces.html)), and it is still being built ([2026 goals](https://rust-lang.github.io/rust-project-goals/2026/open-namespaces.html)). Python accepted reserved prefixes in June 2026 ([PEP 752](https://peps.python.org/pep-0752/)), when more than 3,000 packages from many authors already had names starting with `mcp-` ([count](https://nesbitt.io/2026/07/23/package-name-prefixes.html)). JSR started with a scope for every package ([documentation](https://jsr.io/docs/packages)), and has nothing to migrate.

## What the code says

Code doesn't name owners. A dependency's modules start with the package's name, as `use json.decode` ([packages.modules-of-dependencies](../../reference/04-programs.md#packages.modules-of-dependencies)). Moving a package from git to the registry, or from one owner to another, changes its dependents' manifests and none of their code.

Two packages of one name in a program are E0606 today, wherever they come from ([packages.one-name-one-package](../../reference/04-programs.md#packages.one-name-one-package)). A registry with owners makes that case common: one dependency uses `ada/json` and another uses `bob/json`, and the program's author can change neither. So the registry's RFC should narrow E0606 to two packages of one name in one *manifest*. Modules stay unambiguous, because a package names only the modules of its own dependencies ([packages.imports](../../reference/04-programs.md#packages.imports)). Messages and addresses then need the owner where two packages share a name, as `ada/json.decode.parse`. That is the main cost of this design, and it falls on the tools.

## Versions

The rules of [Versions and compatibility](../../reference/21-versions.md) hold for a package of the registry as they do for a repository. Where they say "repository", they would say "package".

| Rule | In the registry |
| --- | --- |
| **Selection.** The highest version that any manifest asks for, with no lockfile ([versions.selection](../../reference/21-versions.md#versions.selection)) | The same. The registry is never asked which version to use. |
| **Checked numbers.** A version whose number understates its change of the API is E0604 ([versions.checked-versions](../../reference/21-versions.md#versions.checked-versions)) | The registry runs the same check, and refuses the version. A command still checks it before writing it into a manifest, so nobody has to trust the registry for it. |
| **Content.** Content that doesn't match its hash is E0602 ([packages.checked-content](../../reference/04-programs.md#packages.checked-content)) | The same hash. The registry, or a mirror of it, can't change a version that a manifest names. |
| **Filling in.** An entry without `version` or `hash` gets the highest version ([packages.filling-in](../../reference/04-programs.md#packages.filling-in)) | The same, from `owner` alone. |
| **Agreement.** Requests with two major numbers are E0605 ([versions.compatible-selections](../../reference/21-versions.md#versions.compatible-selections)) | The same. |

A published version is never changed and never deleted. Its author can **withdraw** it. Filling in then skips it, and a manifest that already names it keeps building with it, as with a version that Go retracts ([reference](https://go.dev/ref/mod)) or JSR yanks. Selection doesn't change, or a program would change without a change of its manifests.

The first time a hash is written into a manifest, the registry is trusted for it. A public log of every version's hash, which only grows, lets anyone see that the registry gives everyone the same one.

## Beside git

Git dependencies stay. They need no account, they work inside a company, and they are how a fix is tried before it is published.

A version of the registry is a tag of a repository. The author gives the repository and the tag. The registry reads the tree, computes its content hash, checks the version's number, and records the hash. The tag and the registry then hold the same content with the same hash. No command to publish is needed, since a version is already a tag ([packages.versions](../../reference/04-programs.md#packages.versions)).

A package that moves to the registry is asked for in two ways for a while: some manifests name its repository, and others its owner. Today's rules would make these two packages, and E0606. So an entry with `from` counts as one for `ada/json` when two things hold: the package's own manifest says `owner = "ada"`, and the registry records the same hash for that version. Without the second, a fork could call itself `ada/json` and be selected for everyone who depends on it. When the hash isn't the registry's, they are two packages.

The registry refuses a version whose manifest has a dependency from git or a path. A package that anyone can fetch then depends only on packages that anyone can fetch. Its dependencies move first.

## What stays as it is

- **Grants.** An entry's `may` belongs to the entry ([packages.grants](../../reference/04-programs.md#packages.grants)), so no owner is granted anything by name.
- **Ownership.** `ada/json` never becomes `bob/json` without its dependents changing their manifests, so nobody can sell a package's users. An owner can be several people.
- **The cache** is keyed by hash ([packages.fetching](../../reference/04-programs.md#packages.fetching)), and doesn't know where a package came from.
- **Commands.** None is added.

## Open questions

- How a person proves that an owner's name is theirs: an account of the registry's, an account on a git host, or a domain.
- Whether names that look alike, as `ada-l` and `adal`, are refused. `std` and `stilt` are reserved either way.
- Who runs it and who pays for it. The registry can be an index of hashes and tags, with the content still served by git hosts, and hold copies of its own later.
