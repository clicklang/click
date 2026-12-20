# Rust extraction through Charon

## Completed Linux frontend delivery

Click uses Charon as its sole Rust extraction backend. The Linux x86-64 GNU
demonstration checks [basic Rust](../examples/basic-rust/README.md) and the
[matched C and Rust checksum claims](adler32/project/checksum-correspondence.md).
The [shared frontend design](supporting-more-languages.md#frontend-release-checks)
covers both launch hosts. The [language baseline](../roadmap/rust-language-baseline.md)
tracks coverage separately. Consult the [Rust reference](../docs/reference/rust.md)
for accepted programs and contracts.

## Dependency interfaces

[Cargo capture](../docs/reference/rust.md#cargo-registry-dependencies)
resolves the locked graph during a trusted build. `cargo click capture`
can run build scripts and procedural macros. Click verifies the selected
crate, including generated code reached by its roots. Calls into
dependencies use explicitly imported project-local `.interface.click`
contracts. Verification replays offline without Cargo or registry sources.

The [registry example](../tests/fixtures/rust-registry) uses a free-function
contract for `memchr`. The [workspace](../tests/fixtures/rust-workspace)
and [alias](../tests/fixtures/rust-aliases) examples cover local members and
multiple versions. The [Serde example](../tests/fixtures/rust-serde)
records trusted build scripts and procedural macros.

Defer contracts for dependency types, trait implementations and generic
APIs until the kernel can represent the required generic and trait
relationships. Revisit interface distribution then. How a published
interface identifies a resolved package version remains open. For now,
projects review their contracts when upgrading a dependency, even when
the signature stays the same.

## Compiler and proof boundary

The [pinned profile](../src/languages/rust/charon-profile.json) selects the
compiler, driver, extraction options and semantic versions. Charon supplies
typed unstructured basic blocks (ULLBC), resolved calls, places, checks and
drop control flow. Keeping those edges explicit lets Click reason about
branch-specific moves and cleanup while retaining source locations for
contracts and diagnostics.

A capture binds the compiler and extraction identities, source inputs and
target to the artifact. Use `click capture` to prepare it and
`click verify --locked` to check it offline. A successful capture establishes
neither supported execution semantics nor a verified claim.

The adapter must preserve bounds, overflow and panic obligations, selected
drop order and storage lifetimes. The shared engine checks memory authority,
contracts, loop invariants and proofs. Compiler borrow checking alone cannot
establish a sidecar's permission to recover a resource. See the
[borrow authority assessment](rust-borrow-authority-assessment.md).

## Evidence

The [fixture guide](charon-trial/README.md#fixture-guide) maps source features
to proof and refusal tests. The [compiler probes](borrow-probes/README.md)
isolate extraction behavior. Frozen migration sidecars measure compatibility
with earlier proofs and do not determine current language coverage.
