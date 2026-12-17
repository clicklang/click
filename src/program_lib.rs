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
// Cargo can select every library explicitly with --lib. The unit tests
// for these modules live in the shared clicklang harness (src/lib.rs).
#![cfg(not(test))]

use click_kernel::{instrumentation, kernel};

pub mod languages;
pub mod program_types;
pub mod project;
pub mod source;

/// The release whose frontend bundles and Rust locks this library reads.
pub const CLICK_VERSION: &str = env!("CARGO_PKG_VERSION");
