//! Fixtures for checking the program/verifier boundary.
use super::schema::RustExport;
#[cfg(test)]
use super::schema::{Function, MirBlock, MirBody, Place, Span, Type};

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
             "body": [], "mir": {"locals": [], "blocks": [{"statements": [],
                "terminator": {"kind": "return_value", "value": {"kind": "local", "name": "value"}}}]}, "span": span},
            {"name": "caller", "return_type": ty,
             "parameters": [{"name": parameter, "value_type": ty, "span": span}],
             "body": [], "mir": {"locals": [], "blocks": [{"statements": [],
                "terminator": {"kind": "return_value", "value": {"kind": "call", "function": "identity",
                       "arguments": [{"kind": "local", "name": parameter}]}}}]}, "span": span}
        ]
    }))
    .unwrap()
}

#[cfg(test)]
pub(super) fn locked_crate(
    unit: &str,
    manifest: &[u8],
    name: &str,
    source: &[u8],
    capture: &[u8],
) -> RustExport {
    let config: serde_json::Value = serde_json::from_slice(manifest).unwrap();
    let config = serde_json::from_value(config["units"][unit]["crate"].clone()).unwrap();
    let sources = std::collections::BTreeMap::from([(name.into(), source.to_vec())]);
    super::charon::decode_crate(capture, name, source, Some(&config), Some(&sources)).unwrap()
}

#[cfg(test)]
pub(super) fn owned_drop_fixture() -> RustExport {
    locked_crate(
        "owned_drop",
        include_bytes!("../../../design/charon-trial/owned-drop/click.project.json"),
        "records.rs",
        include_bytes!("../../../design/charon-trial/owned-drop/records.rs"),
        include_bytes!(
            "../../../design/charon-trial/owned-drop/.click/captures/owned_drop/records.rs.ullbc"
        ),
    )
}

#[cfg(test)]
pub(super) fn mir_function(
    name: &str,
    parameters: Vec<Place>,
    locals: Vec<Place>,
    blocks: Vec<MirBlock>,
) -> Function {
    Function {
        name: name.into(),
        parameters,
        return_type: Type::Unit,
        span: Span { line: 1, column: 1 },
        sites: vec![],
        body: vec![],
        external: false,
        captures: 0,
        implements: None,
        copy_parameters: Default::default(),
        instance_of: None,
        core_method: None,
        mir: Some(MirBody {
            return_place: "__rust_mir_0".into(),
            locals,
            blocks,
            object_bindings: vec![],
            spellings: Default::default(),
            unnamed_locals: Default::default(),
            compound_literals: Default::default(),
            borrowed_scalars: Default::default(),
        }),
    }
}
