//! Proof regressions consume locked native artifacts. Compiler re-extraction
//! has a separate nightly check and never silently substitutes for a fixture.
use super::*;

pub(super) fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("design/charon-trial/gate-fixtures")
}

pub(super) fn project(name: &str, source: &str) -> Project {
    let fixture = root().join(name);
    assert_eq!(
        fs::read_to_string(fixture.join("borrow.rs")).unwrap(),
        source,
        "the frozen fixture must match the unchanged test input"
    );
    let p = Project::from_fixture(&format!("design/charon-trial/gate-fixtures/{name}"));
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    p
}

// Historical artifacts retain the compiler input's absolute path. Normalize
// that one metadata value; no function, type, span position, or compiler option is
// removed from the comparison.
fn relocated_artifact(bytes: &[u8], source_suffix: &std::path::Path) -> serde_json::Value {
    let mut artifact: serde_json::Value = serde_json::from_slice(bytes).unwrap();
    let files = artifact["data"]["translated"]["files"]
        .as_array_mut()
        .unwrap();
    let mut relocated = 0;
    for file in files {
        if file["name"]["Local"].as_str().is_some_and(|name| {
            name == "borrow.rs" || std::path::Path::new(name).ends_with(source_suffix)
        }) {
            file["name"]["Local"] = "borrow.rs".into();
            relocated += 1;
        }
    }
    assert_eq!(relocated, 1, "expected exactly one matching source file");
    artifact
}

#[test]
fn an_already_relative_gate_artifact_keeps_its_source_metadata() {
    let fixture = root().join("match-in-loop");
    let bytes = fs::read(fixture.join(".click/captures/borrow/borrow.rs.ullbc")).unwrap();
    let original: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let suffix = PathBuf::from("design/charon-trial/gate-fixtures/match-in-loop/borrow.rs");
    assert_eq!(relocated_artifact(&bytes, &suffix), original);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: re-extract every frozen Rust gate fixture with the pinned compiler"]
fn frozen_gate_fixtures_match_live_charon_extraction() {
    let mut fixtures: Vec<_> = fs::read_dir(root())
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.is_dir())
        .collect();
    fixtures.sort();
    assert_eq!(fixtures.len(), 25);
    let mut added_layouts = std::collections::BTreeMap::new();
    for fixture in fixtures {
        let name = fixture.file_name().unwrap().to_str().unwrap();
        let source = fs::read_to_string(fixture.join("borrow.rs")).unwrap();
        let p = project(name, &source);
        p.prepared().unwrap();
        let artifact = fs::read(p.artifact("borrow.rs")).unwrap();
        p.refresh().unwrap();
        p.prepared().unwrap();
        let frozen_suffix = PathBuf::from("design/charon-trial/gate-fixtures")
            .join(name)
            .join("borrow.rs");
        let expected = relocated_artifact(&artifact, &frozen_suffix);
        let mut actual: serde_json::Value =
            serde_json::from_slice(&fs::read(p.artifact("borrow.rs")).unwrap()).unwrap();
        // An artifact frozen before sizes were recorded has none. Those of
        // the live one are checked below, not dropped.
        if expected.get("instance_layouts").is_none()
            && let Some(layouts) = actual.as_object_mut().unwrap().remove("instance_layouts")
        {
            for (ty, layout) in layouts.as_object().unwrap() {
                let known = added_layouts.insert(ty.clone(), layout.clone());
                assert!(known.is_none_or(|known| known == *layout), "{name}: {ty}");
            }
        }
        assert!(
            actual == expected,
            "{name}: native artifact changed after source-path relocation"
        );
    }
    assert_eq!(
        serde_json::to_value(added_layouts).unwrap(),
        serde_json::json!({
            "Tuple(2)<&Shared [Integer(Unsigned(U8))],&Shared [Integer(Unsigned(U8))]>": [32, 8],
            "Tuple(2)<Integer(Signed(I32)),Bool>": [8, 4],
            "Tuple(2)<Integer(Unsigned(Usize)),Bool>": [16, 8],
            "core::option::Option<&Shared Integer(Unsigned(U8))>": [8, 8],
            "core::slice::iter::Iter<Integer(Unsigned(U8))>": [16, 8],
        }),
        "sizes the frozen artifacts do not record"
    );
}
