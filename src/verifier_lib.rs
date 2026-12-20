//! Surface elaboration, proof orchestration and verification.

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
#![cfg_attr(all(test, feature = "fast-gate"), allow(dead_code, unused_imports))]

#[macro_use(interned)]
extern crate click_kernel;
use click_kernel::{NominalId, id_hash, instrumentation, kernel, persistent};
use click_program::{languages, program_types, project, source};

pub mod inputs;
pub mod surface;

#[cfg(test)]
extern crate self as click;
#[cfg(test)]
use click_program::workspace_root;
#[cfg(test)]
mod kernel_integration_tests;
#[cfg(test)]
mod program_tests;
