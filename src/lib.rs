// Proof and kernel operations intentionally pass explicit contexts, while the
// recursive proof AST and validity errors favor direct values over pervasive
// boxing. Keep these structural tradeoffs explicit while denying other Clippy
// warnings in CI and local development.
#![allow(clippy::large_enum_variant)]
#![allow(clippy::result_large_err)]
// Alpha keys and interned registered loads refer to each other through `Arc`,
// and proving the resulting cycle `Sync` takes the trait solver past the
// default depth.
#![recursion_limit = "320"]
#![allow(clippy::too_many_arguments)]
// Interned kernel terms carry `Arc`-shared memo cells, so every set and map
// keyed by a term looks mutable to Clippy. The cells are content-derived
// caches that never change a key's hash or ordering.
#![allow(clippy::mutable_key_type)]
// Kernel proof types name their obligation, presentation, and execution
// parameters explicitly; a `type` alias would hide exactly the parameters a
// reviewer has to check.
#![allow(clippy::type_complexity)]
// Proof structures are thread-local by construction and share their
// substructure through `Arc` without ever crossing a thread boundary.
#![allow(clippy::arc_with_non_send_sync)]
// Tests compiled only for nightly can share helpers with the fast gate.
// The ordinary configurations still check for dead code and unused imports.
#![cfg_attr(all(test, feature = "fast-gate"), allow(dead_code, unused_imports))]

pub use click_kernel::{instrumentation, kernel};
pub use click_program::{languages, project};
pub use click_verifier::surface;

pub use click_kernel::{NominalId, TypeId};

pub mod cli;
pub mod docs;
pub mod nightly_report;

// Run the API and corpus fixtures against the same libraries as the CLI.
#[cfg(all(test, feature = "fast-gate"))]
extern crate self as click;
#[cfg(all(test, feature = "fast-gate"))]
mod gate_tests;

#[test]
fn frontend_bundles_match_the_cli_release() {
    // The CLI installs bundles under its version. The production program
    // crate must look them up under that same version.
    assert_eq!(click_program::CLICK_VERSION, env!("CARGO_PKG_VERSION"));
}
