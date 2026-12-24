//! The C program-language frontend and source model.

pub mod address_taken;
pub mod compiler_import;
pub mod function_names;
pub mod integer_specifiers;
pub(crate) mod option_profile;
pub(crate) mod projection;
pub mod source;
#[cfg(any(test, feature = "test-support"))]
pub use source_map::CSourceMap;
pub(crate) mod source_map;
mod standard_macros;
pub mod syntax;
pub(crate) mod system_headers;
pub mod target;
pub mod thread_runtime;
pub mod variadic;

#[cfg(any(test, feature = "test-support"))]
pub mod linux_rbtree_fixture;
#[cfg(test)]
mod linux_rbtree_tests;
#[cfg(test)]
mod tests;
