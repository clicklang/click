// Proof and kernel operations intentionally pass explicit contexts, while the
// recursive proof AST and validity errors favor direct values over pervasive
// boxing. Keep these structural tradeoffs explicit while denying other Clippy
// warnings in CI and local development.
#![allow(clippy::large_enum_variant)]
#![allow(clippy::result_large_err)]
// Alpha keys and interned registered loads refer to each other through `Arc`,
// and proving the resulting cycle `Sync` takes the trait solver past the
// default depth. At 320 the proof sat close enough to the limit that whether
// it overflowed depended on evaluation order, so an incremental build over a
// cache from a neighbouring commit hit rustc's "unstable fingerprints for
// evaluate_obligation" ICE while a clean build passed; 512 leaves headroom.
#![recursion_limit = "512"]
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

// The verifier allocates and frees persistent-map nodes and terms at a high
// rate; glibc malloc and free were about a fifth of all verifier time.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

pub mod cli;
pub mod docs;
mod id_hash;
pub mod instrumentation;
pub mod kernel;
pub mod languages;
pub mod nightly_report;
mod omt_census;
mod persistent;
pub mod project;
mod source;
pub mod surface;

// Integration-style proof fixtures share this crate's cfg(test) build in the
// fast gate. The standalone integration targets remain available to nightly.
// Unit tests share their claim helpers (`tests/support/claims.rs`) too.
#[cfg(test)]
extern crate self as click;
#[cfg(all(test, feature = "fast-gate"))]
mod gate_tests;

// The opaque type is available to checking without importing a planner.
pub(crate) use kernel::search::SearchPermission;
