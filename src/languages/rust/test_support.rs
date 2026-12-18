//! Fixtures for checking the program/verifier boundary.
use super::schema::RustExport;

#[cfg(feature = "test-support")]
pub use super::{
    charon::{ExtractionArtifact, decode, decode_crate},
    import::{adler_lock, prepared_for_test},
};
use serde_json::json;

#[cfg(feature = "test-support")]
pub fn lower(export: &RustExport) -> Result<super::lowering::LoweredRust, String> {
    super::lowering::lower(export)
}

pub fn return_call_fixture(parameter: &str) -> RustExport {
    let span = json!({"line": 1, "column": 1});
    let ty = json!({"kind": "i32"});
    serde_json::from_value(json!({
        "schema": super::schema::SCHEMA,
        "compiler_commit": "test", "target": super::schema::TARGET,
        "edition": "2021", "overflow_checks": true, "panic": "abort",
        "mir_opt_level": 0, "logical_source": "returns.rs", "records": [],
        "functions": [
            {"name": "identity", "return_type": ty,
             "parameters": [{"name": "value", "value_type": ty, "span": span}],
             "body": [{"kind": "return", "value": {"kind": "local", "name": "value"}}],
             "mir": null, "span": span},
            {"name": "caller", "return_type": ty,
             "parameters": [{"name": parameter, "value_type": ty, "span": span}],
             "body": [{"kind": "return", "value": {"kind": "call", "function": "identity",
                       "arguments": [{"kind": "local", "name": parameter}]}}],
             "mir": null, "span": span}
        ]
    }))
    .unwrap()
}
