# Rust support on the launch hosts and for crates with dependencies

Soundness: incomplete. Click supports direct local library dependencies. Registry and transitive dependencies remain open.
No false acceptance is known.

## Ruling and scope

Maintainer direction, 2026-11-10: Click's public claim is that it supports C,
C++, and Rust, with no ranking among them. Both host installation and third-party
dependencies are launch work.

Maintainer direction, 2026-11-24, settles the scope of both:

- **Hosts.** The Rust front end's launch hosts are the C++ front end's:
  `x86_64-unknown-linux-gnu` and `aarch64-apple-darwin` (the matrix in
  `.github/workflows/cpp-frontend.yml`). The other release hosts in the
  `targets` of `[workspace.metadata.dist]` in `Cargo.toml` (Linux musl on
  x86-64 and AArch64, Linux GNU on AArch64, Windows on x86-64 and AArch64,
  and macOS x86-64) keep the unavailable-platform diagnostic for both front
  ends. The C++ side is recorded in
  [C++ installation](../docs/reference/cli/versions.md#languages).
- **Dependencies.** A third-party crate is a library under the
  [library-interface rule](../docs/concepts/library-interfaces.md): Click
  never imports, verifies or re-implements a dependency's code and sees it
  only through interfaces Click defines. Only the user's own crate is
  verified. Each dependency function or type the crate uses needs a Click
  interface, the same mechanism as core and std items such as `Vec::pop`; a
  call without one is refused by name. Cargo resolves dependencies at capture
  time. Build scripts and procedural macros run at capture and are trusted
  like the compiler. Code that derive macros generate lands in the user's
  crate and is verified like any user code; an unsupported construct there is
  refused, which is acceptable for launch.

This supersedes the 2026-10-15 decision that Linux x86-64 GNU is the whole
Rust launch scope. The
[completed Linux front-end delivery](../design/rust-charon-assessment.md#completed-linux-frontend-delivery)
stays as delivered; this item extends it. Broader Rust language coverage is
not part of this item. See the [Rust reference](../docs/reference/rust.md)
for the supported subset and [pointer model](../design/pointer-model.md#rust-raw-pointers)
for constraints on unsafe Rust.

## Today

- **Hosts.** The release workflow builds and tests native bundles on
  Linux x86-64 GNU and macOS arm64. Both use the Linux x86-64 verification
  target and compare captures to the same committed lock. A tagged release
  with both assets and clean installs is still required.
- **Dependencies.** The [direct path subset](../docs/reference/rust.md#cargo-path-dependencies)
  reads explicitly listed manifests and builds local libraries with rustc.
  A sidecar imports a project-local `.interface.click` contract for each
  dependency function it reaches. The two-crate regression in
  `tests/fixtures/rust-path-dependency/` replays offline with the locked
  manifests and sources present. Cargo resolution and registry packages
  remain open.
- **Release.** No tagged Click release exists yet. A first tagged release
  whose assets carry both front ends, installed clean-room on each launch
  host, is part of launch for this item and for
  [C++ installation](../docs/reference/cli/versions.md#languages).

## Requirements

1. **Launch hosts.** The Rust front end installs with `click add rust` on
   `x86_64-unknown-linux-gnu` and `aarch64-apple-darwin`. Other hosts keep
   the unavailable-platform diagnostic, and the installer, the
   [version manager reference](../docs/reference/cli/versions.md) and the
   [coverage matrix](../docs/reference/coverage.md) name the two hosts. Locks
   stay byte-identical across the two hosts for equal inputs, as the
   [shared front-end design](#shared-front-end-design) requires. Because the
   fixed profile targets `x86_64-unknown-linux-gnu` on every host
   ([supported semantics](../docs/reference/rust.md#supported-semantics)),
   the macOS bundle extracts for that target and carries its standard
   library, and the docs say that a crate is verified as that target on
   every host, so `cfg` code for another target is not what is checked.
2. **Crates with dependencies.** The remaining work:
   - **Cargo resolution and locking.** A project unit describes a crate by
     its Cargo manifest and lockfile. `click capture` lets Cargo resolve the
     dependencies, and the Click lock pins and hashes every dependency input
     the compiler reads, so offline verification on a fresh clone needs
     neither the network nor a registry.
   - **Dependency interfaces.** Extend explicit free-function contracts to
     dependency types, trait implementations and generics. Decide how to
     associate distributed interfaces with resolved package versions.
   - **Cargo itself.** Decide whether the front-end bundle carries `cargo`
     at the pinned toolchain or capture uses the user's, and how crate
     features are selected and recorded.
   - **Refusal diagnostics.** A dependency function or type without an
     interface is refused with a diagnostic naming the crate and the item,
     only when the selected roots reach it. An unsupported construct in
     derive-generated code is refused naming the derive and the construct.
   - **Trust.** Build scripts and procedural macros that run at capture are
     recorded as a trust assumption beside the compiler's
     ([What Click trusts](../docs/concepts/trust.md)).

## Intended regression

- **Hosts.** The installed-layout regression of the Linux delivery,
  `tests/rust_release_install.rs::rust_release_archive_installs_and_verifies`,
  installs the release archive, relocates `CLICK_HOME`, reproduces the
  committed `examples/basic-rust` lock byte for byte, and verifies it with the
  front end removed. It must run on both launch hosts in
  `.github/workflows/rust-frontend.yml`, as the C++ one does.
  (The adler2 project is captured and verified only by
  `tests/rust_import/frontend.rs::installed_rust_frontend_extracts_and_verifies_without_rustup`,
  against a source-built front end; no adler2 lock is committed or compared.)
- **Dependencies.** A small fixture crate with one real third-party
  dependency from a pinned source, and one verified function that calls into
  it through a Click interface the fixture supplies. The proposed dependency
  is `memchr`: widely used, and its `memchr::memchr(needle: u8, haystack:
  &[u8]) -> Option<usize>` uses only types Click already supports, so the
  demonstration tests the dependency route rather than language coverage.
  Language coverage a dependency needs is
  [rust-language-baseline.md](rust-language-baseline.md). The test locks it, verifies it offline with the
  dependency source and the front end removed, and checks three refusals: a
  changed dependency source, a dependency missing from the lock, and a call
  into a dependency item that has no interface.

## Violated invariant

A user who installs a Click release can verify a Rust project with that
release alone, on a launch host, when the project is an ordinary crate with
dependencies.

## Acceptance criteria

- `click add rust` succeeds on both launch hosts; other hosts get the
  unavailable-platform diagnostic, and the docs name the two hosts.
- The installed-layout regression passes on both launch hosts, and locks for
  equal inputs are byte-identical across them.
- The dependency fixture locks and verifies offline, and its three refusals
  pass.
- The Rust reference describes the Cargo workflow, how a dependency's
  interface is supplied, and the refusals; trust lists build scripts and
  procedural macros. The "does not ...
  resolve third-party dependencies" wording leaves the
  [Rust reference](../docs/reference/rust.md).
- A tagged release carries the Rust front end for both launch hosts.

## Shared front-end design

This section is the shared design for the C++ and Rust front ends, moved
here when the C++ front end was delivered
([C++ installation](../docs/reference/cli/versions.md#languages)); the Rust front
end follows it.
[Project units](../docs/reference/cli/capture.md#project-units) describes project configuration and the lock
format for all three languages.

- **Install layout and versioning.** Each Click version pins exactly one
  version of each front end. Front ends install beside that version of
  `click` in the `CLICK_HOME` layout that `click upgrade` and `click version`
  manage, so that switching versions switches front ends.
  The user can list which front ends are installed, with their versions.
- **Location.** A front end is resolved in a single documented order:
  1. an explicit per-front-end override, for development only;
  2. the installed front end matching the running `click`;
  3. otherwise, an error that says how to install it.

  Both runtimes already follow this order (`src/languages/cpp/runtime.rs`,
  `src/languages/rust/runtime.rs`), and `CLICK_CPP_EXPORTER` is documented
  as a development override. The Rust `runtime::resolve` keeps a legacy
  `exporter` path parameter that its only caller passes as `None`; remove it,
  since config files carry no front-end paths.
- **Identity handshake.** Before running a front end, Click asks it for its
  identity and compares that with the compiled-in pin. Rust's
  `src/languages/rust/charon-profile.json` is the model: it pins the
  extractor revision and version, the compiler commit, the toolchain, the
  flags, and the named semantic versions. C++ gets an equivalent profile.
- **Lock files.** Every language shares the lock envelope
  (`src/languages/envelope.rs`) and input handling
  (`src/languages/inputs.rs`). Each front end
  contributes its release identity and semantic profile to that envelope.
- **Errors.** Both languages share the same diagnostic categories and wording
  for a missing front end and a version mismatch.
- **Regression shape.** Each front end has an installed-layout test that
  runs without the repository's `target/` directory, as described under each
  issue's intended regression.
