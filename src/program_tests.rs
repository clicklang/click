//! Tests at the boundary between imported programs and Surface verification.
mod c;
#[cfg(not(feature = "fast-gate"))]
mod imports;
#[cfg(not(feature = "fast-gate"))]
mod linux_rbtree;

use crate::kernel::ProgramStatement;
use crate::languages::rust::schema::{self as out, Expression as E, RustExport, Type};
use crate::languages::rust::test_support::{decode, decode_crate, lower, prepared_for_test};
use crate::surface::ProgramVerificationSession;
mod array_lengths_tests;
mod array_reference;
mod charon;
#[cfg(not(feature = "fast-gate"))]
mod chunks;
#[cfg(not(feature = "fast-gate"))]
mod constants;
mod constructors;
#[cfg(not(feature = "fast-gate"))]
mod move_regressions;
mod owned_parameter_regressions;
mod record_pointer_fields;
#[cfg(not(feature = "fast-gate"))]
mod return_calls;
#[cfg(not(feature = "fast-gate"))]
mod shared_arrays;
mod slice_into_iteration_tests;
mod split_slices_tests;
