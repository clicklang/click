//! Target-language frontends, imported programs and project loading.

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
use click_kernel::{NominalId, TypeId, instrumentation, kernel, types};
mod interface_types;

pub mod languages;
pub mod program_types;
pub mod project;
pub mod source;

/// The release whose frontend bundles and Rust locks this library reads.
pub const CLICK_VERSION: &str = env!("CARGO_PKG_VERSION");

/// Repository fixtures are shared by the program and verifier test targets.
#[cfg(any(test, feature = "test-support"))]
pub fn workspace_root() -> &'static std::path::Path {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
}
