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
pub(super) fn owned_drop_fixture() -> RustExport {
    let config: serde_json::Value = serde_json::from_slice(include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../design/charon-trial/owned-drop/click.project.json"
    )))
    .unwrap();
    let config = serde_json::from_value(config["units"]["owned_drop"]["crate"].clone()).unwrap();
    let source = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../design/charon-trial/owned-drop/records.rs"
    ));
    let sources = std::collections::BTreeMap::from([("records.rs".into(), source.to_vec())]);
    super::charon::decode_crate(
        include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../design/charon-trial/owned-drop/.click/captures/owned_drop/records.rs.ullbc"
        )),
        "records.rs",
        source,
        Some(&config),
        Some(&sources),
    )
    .unwrap()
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
