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

#[cfg(test)]
use click_kernel::{id_hash, persistent};
pub use click_kernel::{instrumentation, kernel};

pub mod cli;
pub mod docs;
pub mod nightly_report;

#[cfg(not(test))]
use click_program::source;
#[cfg(not(test))]
pub use click_program::{languages, project};
#[cfg(not(test))]
pub use click_verifier::surface;

// Frontend unit tests invoke Surface, and Surface tests use the CLI fixture
// loaders. Keep their private helpers in one test harness without introducing
// reverse package dependencies. Standalone integration tests use the facade.
#[cfg(test)]
pub mod languages;
#[cfg(test)]
mod program_types;
#[cfg(test)]
pub mod project;
#[cfg(test)]
mod source;
#[cfg(test)]
pub mod surface;

// Integration-style proof fixtures share this crate's cfg(test) build in the
// fast gate. The standalone integration targets remain available to nightly.
// Unit tests share their claim helpers (`tests/support/claims.rs`) too.
#[cfg(test)]
extern crate self as click;
#[cfg(all(test, feature = "fast-gate"))]
mod gate_tests;

#[cfg(test)]
mod kernel_integration_tests;

#[test]
fn frontend_bundles_match_the_cli_release() {
    // The CLI installs bundles under its version. The production program
    // crate must look them up under that same version.
    assert_eq!(click_program::CLICK_VERSION, env!("CARGO_PKG_VERSION"));
}
