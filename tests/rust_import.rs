use click::surface::ProgramVerificationSession;
use std::fs;
use std::path::{Path, PathBuf};
#[cfg(not(feature = "fast-gate"))]
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

#[path = "support/claims.rs"]
mod claims;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn rust_integer_literal_documentation_preserves_contextual_types() {
    let source = include_str!("fixtures/rust-verification/integer_literals.click");
    let sources = [("literals.rs", "")];
    click::surface::verify_c_sources(source, &sources).unwrap();
    let invalid = source.replace("ensures word == 65_535u16", "ensures word == 65_534u16");
    assert_ne!(invalid, source);
    assert!(click::surface::verify_c_sources(&invalid, &sources).is_err());
}

const SOURCE: &str = include_str!("../examples/basic-rust/borrow.rs");
#[cfg(not(feature = "fast-gate"))]
const FIELD_BORROW_GUARD_SOURCE: &str = include_str!("../examples/rust-field-borrow/guard.rs");
const SIDECAR: &str = include_str!("../examples/basic-rust/borrow.click");
struct Project {
    /// Where the test's sidecars live.
    root: PathBuf,
    /// The project root, holding the project file, lock and artifacts: `root`
    /// itself, or its ancestor for a fixture that is part of a larger project.
    project: PathBuf,
    /// The temporary directory holding the copy, removed on drop.
    scratch: PathBuf,
}
impl Project {
    fn isolated(source: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "click-rust-import-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&root).unwrap();
        fs::write(root.join("borrow.rs"), source).unwrap();
        fs::write(root.join("borrow.click"), SIDECAR).unwrap();
        Self {
            project: root.clone(),
            scratch: root.clone(),
            root,
        }
    }
    /// A single-file Rust project: `borrow.rs` as the one source of unit
    /// `borrow`.
    fn new(source: &str) -> Self {
        let p = Self::isolated(source);
        fs::write(
            p.project_file(),
            r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}}}}}"#,
        )
        .unwrap();
        p
    }
    #[cfg(not(feature = "fast-gate"))]
    fn with_crate_roots(source: &str, roots: &[&str]) -> Self {
        let p = Self::isolated(source);
        let project = serde_json::json!({"units": {"borrow": {
            "language": "rust",
            "sources": {"borrow.rs": {}},
            "crate": {
                "name": "borrow",
                "edition": "2021",
                "features": [],
                "roots": roots,
                "files": ["borrow.rs"]
            }
        }}});
        fs::write(p.project_file(), serde_json::to_vec(&project).unwrap()).unwrap();
        p
    }
    /// Where a test writes an import description in the per-sidecar config
    /// format of earlier releases, for [`Project::adopt_config`] to translate.
    fn config(&self) -> PathBuf {
        self.root.join("borrow.import-description.json")
    }
    /// Replaces the legacy import config with the equivalent project unit:
    /// the config's source, and its crate description when it has one.
    fn adopt_config(&self) {
        let config: serde_json::Value =
            serde_json::from_slice(&fs::read(self.config()).unwrap()).unwrap();
        let source = config["source"].as_str().unwrap();
        let mut unit = serde_json::json!({"language": "rust", "sources": {source: {}}});
        let mut name = "borrow".to_string();
        if let Some(crate_config) = config.get("crate") {
            name = crate_config["name"].as_str().unwrap().to_string();
            unit["crate"] = serde_json::json!({
                "name": crate_config["name"],
                "edition": crate_config["edition"],
                "features": crate_config["features"],
                "roots": crate_config["roots"],
                "files": crate_config["files"],
            });
        }
        fs::write(
            self.project_file(),
            serde_json::to_vec_pretty(&serde_json::json!({"units": {name: unit}})).unwrap(),
        )
        .unwrap();
        fs::remove_file(self.config()).unwrap();
    }
    /// The project file as JSON, and its one unit's name.
    fn project_json(&self) -> (serde_json::Value, String) {
        let project: serde_json::Value =
            serde_json::from_slice(&fs::read(self.project_file()).unwrap()).unwrap();
        let name = project["units"]
            .as_object()
            .unwrap()
            .keys()
            .next()
            .unwrap()
            .clone();
        (project, name)
    }
    /// A copy of a committed fixture directory: its project file, project
    /// lock and prepared artifacts, sources and sidecars.
    fn from_fixture(directory: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "click-rust-fixture-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        copy_tree(
            &PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(directory),
            &root,
        );
        Self {
            project: root.clone(),
            scratch: root.clone(),
            root,
        }
    }
    /// A copy of the committed directory `tree`, which holds the project
    /// `project` beside the vendored trees its units read, working in the
    /// project's directory `part`: the adler2 crate of the Adler-32 project.
    fn from_fixture_part(tree: &str, project: &str, part: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let scratch = std::env::temp_dir().join(format!(
            "click-rust-fixture-part-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let repository = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        copy_tree(&repository.join(tree), &scratch.join(tree));
        let project = scratch.join(tree).join(project);
        Self {
            root: project.join(part),
            project,
            scratch,
        }
    }
    fn project_file(&self) -> PathBuf {
        self.project.join("click.project.json")
    }
    /// The prepared import `borrow.click` selects: through the project's
    /// units when the project has a project file, otherwise through the
    /// per-sidecar import config.
    fn prepared(&self) -> Result<click::languages::rust::PreparedRustImport, String> {
        let sidecar = self.root.join("borrow.click");
        let source = fs::read_to_string(&sidecar).unwrap();
        if source
            .lines()
            .filter_map(|line| line.strip_prefix("verifying \""))
            .filter_map(|rest| rest.split('"').next())
            .any(|path| self.lists(&self.root.join(path)))
        {
            return prepared_sidecar(&sidecar);
        }
        // A sidecar that names no unit source selects the project's one unit.
        let (project, unit) = self.project_json();
        let source = project["units"][&unit]["sources"]
            .as_object()
            .unwrap()
            .keys()
            .next()
            .unwrap()
            .clone();
        let path = fs::canonicalize(self.root.join(&source)).ok();
        match click::project::Project::load(&self.project_file())?
            .prepared_sources(&[(source, path)])?
        {
            Some(click::project::UnitSelection::Program(
                click::languages::PreparedProgram::Rust(import),
            )) => Ok(import),
            _ => Err("expected a prepared Rust unit".into()),
        }
    }
    /// The project's one unit, whose source the sidecar names `spelling`.
    fn prepared_as(&self, spelling: &str) -> click::languages::rust::PreparedRustImport {
        let (project, unit) = self.project_json();
        let sources = project["units"][&unit]["sources"].as_object().unwrap();
        let path = fs::canonicalize(self.root.join(sources.keys().next().unwrap())).ok();
        let prepared = click::project::Project::load(&self.project_file())
            .unwrap()
            .prepared_sources(&[(spelling.into(), path)])
            .unwrap();
        match prepared {
            Some(click::project::UnitSelection::Program(
                click::languages::PreparedProgram::Rust(import),
            )) => import,
            _ => panic!("expected a prepared Rust unit"),
        }
    }
    /// Whether a unit of the project lists the source at `path`.
    fn lists(&self, path: &Path) -> bool {
        let Ok(path) = fs::canonicalize(path) else {
            return false;
        };
        let (project, _) = self.project_json();
        project["units"].as_object().unwrap().values().any(|unit| {
            let root = self.project.join(unit["root"].as_str().unwrap_or("."));
            unit["sources"]
                .as_object()
                .unwrap()
                .keys()
                .any(|source| fs::canonicalize(root.join(source)).ok().as_ref() == Some(&path))
        })
    }
    fn refresh(&self) -> Result<(), String> {
        click::project::Project::load(&self.project_file())?.lock()
    }
    fn lock_file(&self) -> PathBuf {
        self.project.join(click::project::LOCK_NAME)
    }
    /// The prepared artifact of the Rust source `source`.
    fn artifact(&self, source: &str) -> PathBuf {
        let project: serde_json::Value =
            serde_json::from_slice(&fs::read(self.project_file()).unwrap()).unwrap();
        let (unit, _) = project["units"]
            .as_object()
            .unwrap()
            .iter()
            .find(|(_, unit)| unit["sources"].get(source).is_some())
            .expect("a unit lists the source");
        self.project
            .join(click::project::ARTIFACT_DIRECTORY)
            .join(unit)
            .join(format!("{source}.ullbc"))
    }
    #[cfg(not(feature = "fast-gate"))]
    /// The `--claim` location of the claim `text` points at in the sidecar
    /// as it is now ([`claims::position`]).
    #[track_caller]
    fn claim(&self, text: &str) -> String {
        claims::location(&self.root.join("borrow.click"), text)
    }
    #[cfg(not(feature = "fast-gate"))]
    fn cli(&self, args: &[&str]) -> std::process::Output {
        // `click audit expansion` re-expands and re-verifies every site of a
        // claim, tens of seconds on these examples against under a second
        // for `verify`. These tests name the expansion audit: a bare
        // `click audit` also runs the whole-container raise-lower and
        // fact-stability audits, which the nightly audit jobs already run,
        // and which `--max-sites` does not narrow. The gate has a ten-minute
        // budget, so it leaves audits to the nightly run
        // (`scripts/check.sh --nightly`).
        if args.first() == Some(&"audit") && std::env::var_os("CLICK_NIGHTLY").is_none() {
            return Command::new("true").output().unwrap();
        }
        Command::new(env!("CARGO_BIN_EXE_click"))
            .args(args)
            .arg(self.root.join("borrow.click"))
            .output()
            .unwrap()
    }
}
/// The prepared Rust unit a sidecar selects through its project's units.
fn prepared_sidecar(sidecar: &Path) -> Result<click::languages::rust::PreparedRustImport, String> {
    let source = fs::read_to_string(sidecar).unwrap();
    match click::cli::read_verification_inputs(sidecar, &source)? {
        click::cli::VerificationInput::PreparedProgram(
            click::languages::PreparedProgram::Rust(import),
        ) => Ok(import),
        _ => Err("expected a prepared Rust unit".into()),
    }
}

fn copy_tree(from: &std::path::Path, to: &std::path::Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}
impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.scratch);
    }
}

/// `sizeof` of a struct of 2 GiB or more is its size. An `int32` literal read
/// it as negative.
#[test]
fn a_struct_of_two_gibibytes_has_its_own_size() {
    let project = Project::new(
        "#[repr(C)] pub struct B { pub x: i32, pub y: [u8; 1100000000], pub z: [u8; 1100000000], pub w: i32 }
pub fn f(b: &B) -> i32 { 1 }",
    );
    let unit = serde_json::json!({"units": {"borrow": {
        "language": "rust",
        "sources": {"borrow.rs": {}},
        "crate": {"name": "borrow", "edition": "2024", "features": [],
            "roots": ["borrow::f"], "files": ["borrow.rs"]},
    }}});
    fs::write(project.project_file(), unit.to_string()).unwrap();
    project.refresh().unwrap();
    let import = project.prepared().unwrap();
    let path = project.root.join("borrow.click");
    let verify = |claim: &str| {
        let sidecar = format!("verifying \"borrow.rs\";\ntheorem size() {{ ensures {claim}; }}\n");
        fs::write(&path, &sidecar).unwrap();
        let sidecar = click::cli::read_click_project(&path, &sidecar).unwrap();
        click::surface::verify_program_prepared_project(&sidecar, &import)
            .map(|_| ())
            .map_err(|error| error.message().to_string())
    };
    verify("sizeof(borrow::B) == 2200000008u64").unwrap();
    let error = verify("sizeof(borrow::B) < 0").unwrap_err();
    assert!(error.contains("`2200000008u64 < 0`"), "{error}");
}

/// Two crates of one project can each have a `Packet`, or a `count`. What is
/// proved for one is used in the other only when the captures agree.
#[test]
fn an_import_is_compared_between_two_rust_programs() {
    let verify_copy =
        |copy: Option<&str>, theirs: (&str, &str), ours: (&str, &str)| -> Result<(), String> {
            let prepare = |(fixture, sidecar): (&str, &str)| {
                let project = Project::from_fixture(fixture);
                fs::write(project.root.join("borrow.click"), sidecar).unwrap();
                let prepared = project.prepared().unwrap();
                (project, prepared)
            };
            let (their_project, mut their_import) = prepare(theirs);
            if let Some(copy) = copy {
                their_import = their_project.prepared_as(copy);
            }
            let (project, our_import) = prepare(ours);
            fs::create_dir(project.root.join("other")).unwrap();
            fs::write(project.root.join("other/theirs.click"), theirs.1).unwrap();
            let entry = format!("import \"other/theirs.click\";\n{}", ours.1);
            let path = project.root.join("borrow.click");
            let project =
                click::cli::read_click_project(&path, &entry)?.with_imported_captures([(
                    "other/theirs.click".to_string(),
                    Ok(click::project::UnitSelection::Program(
                        (&their_import).into(),
                    )),
                )]);
            click::surface::verify_program_prepared_project(&project, &our_import)
                .map(|_| ())
                .map_err(|error| error.message().to_string())
        };
    let verify = |theirs, ours| verify_copy(None, theirs, ours);
    let states = (
        "design/charon-trial/array-states",
        "verifying \"states.rs\";\ntheorem size() { ensures sizeof(struct Packet) == 24u64; }\n",
    );
    let packets = "design/charon-trial/plain-record-loop";
    let packet = (
        packets,
        "verifying \"loop.rs\";\ntheorem size() { ensures sizeof(struct Packet) == 4u64; }\n",
    );
    let error = verify(
        states,
        (
            packets,
            "verifying \"loop.rs\";\ntheorem absurd() { ensures 0 == 1 by { apply(size()); close(); } }\n",
        ),
    )
    .unwrap_err();
    assert!(error.contains("declare `Packet` differently"), "{error}");
    verify(
        packet,
        (
            packets,
            "verifying \"loop.rs\";\ntheorem again() { ensures sizeof(struct Packet) == 4u64 by { apply(size()); close(); } }\n",
        ),
    )
    .unwrap();

    let loops = "design/charon-trial/gate-fixtures/loops";
    let shadowed = "design/charon-trial/gate-fixtures/shadowed-parameters";
    let count = "verifying \"borrow.rs\";\nfn count(n: i32) -> i32 { requires n == 0; ensures result == 0; }\n";
    let accumulate = "verifying \"borrow.rs\";\nfn accumulate(n: i32, value: i32) -> i32 { requires n == 0; ensures result == 0; }\n";
    let rebind = "verifying \"borrow.rs\";\nfn rebind(x: i32) -> i32 { requires x == 1; ensures result == 4; }\n";
    let error = verify((loops, count), (shadowed, rebind)).unwrap_err();
    assert!(error.contains("define `count` differently"), "{error}");
    verify((loops, count), (loops, accumulate)).unwrap();

    // Their crate can sit at another path, which their locals and literals name.
    let copy = Some("copy.rs");
    let error = verify_copy(copy, (loops, count), (shadowed, rebind)).unwrap_err();
    assert!(error.contains("define `count` differently"), "{error}");
    verify_copy(copy, (loops, count), (loops, accumulate)).unwrap();
    let refs = "design/charon-trial/generic-refs";
    verify_copy(
        copy,
        (
            refs,
            "verifying \"refs.rs\";\nfn generic_refs::peek<T: Copy>(value: &T) -> T { views *value; ensures result == *value; }\n",
        ),
        (refs, "verifying \"refs.rs\";\ntheorem t() { ensures 0 == 0; }\n"),
    )
    .unwrap();
    let literal = "design/charon-trial/expression-temporaries";
    verify_copy(
        copy,
        (
            literal,
            "verifying \"temporaries.rs\";\nfn checked_message(o: Option<u32>, a: u32, b: u32) -> u32 { requires o != Option<u32>::None; requires b <= a; ensures o == Option<u32>::Some(result); }\n",
        ),
        (literal, "verifying \"temporaries.rs\";\ntheorem t() { ensures 0 == 0; }\n"),
    )
    .unwrap();
}

const CHARON_SOURCE: &str = include_str!("../design/charon-trial/trial.rs");
const CHARON_SIDECAR: &str = include_str!("../design/charon-trial/trial.click");
fn charon_project() -> Project {
    let p = Project::from_fixture("design/charon-trial");
    fs::write(p.root.join("borrow.click"), CHARON_SIDECAR).unwrap();
    p
}
const CHARON_OWNED_ARRAY_SIDECAR: &str =
    include_str!("../design/charon-trial/owned-array-fields/owned.click");
fn charon_owned_array_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/owned-array-fields");
    fs::write(p.root.join("borrow.click"), CHARON_OWNED_ARRAY_SIDECAR).unwrap();
    p
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.7s in the parallel gate"]
fn charon_owned_array_fields_check_moves_states_boundaries_and_frames() {
    let p = charon_owned_array_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_OWNED_ARRAY_SIDECAR, &prepared)
        .unwrap();
    for (head, invalid) in [
        (
            "fn construct(",
            CHARON_OWNED_ARRAY_SIDECAR
                .replace("requires index < 4u64;", "requires index == 4294967296u64;"),
        ),
        (
            "fn reassigned(",
            CHARON_OWNED_ARRAY_SIDECAR
                .replace("ensures result == replacement;", "ensures result == value;"),
        ),
        (
            "fn neighboring_fields(",
            CHARON_OWNED_ARRAY_SIDECAR
                .replace("ensures result == 28u32;", "ensures result == 29u32;"),
        ),
        (
            "fn construct(",
            CHARON_OWNED_ARRAY_SIDECAR
                .replace("ensures result == value;", "ensures result != value;"),
        ),
    ] {
        assert_ne!(invalid, CHARON_OWNED_ARRAY_SIDECAR);
        assert!(verify_rust_proof_after(&invalid, &prepared, head).is_err());
    }
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn charon_owned_array_fields_cli_tools_recheck_expanded_certificates() {
    let p = charon_owned_array_project();
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    for claim in [
        "fn moved(value: u32, index: usize) -> u32 {\n    requires index < 4u64;\n    ‸ensures result == value;",
        "ensures result == replacement;",
        "fn copied_value(value: u32) -> u32 {\n    ‸ensures result == value;",
        "ensures result == 31u8;",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}
#[test]
#[ignore = "requires the separately built pinned Charon/compiler"]
fn charon_owned_array_fields_live_refresh_and_compiler_rejections() {
    let p = charon_owned_array_project();
    p.refresh().unwrap();
    ProgramVerificationSession::new_program_prepared(
        CHARON_OWNED_ARRAY_SIDECAR,
        p.prepared().unwrap(),
    )
    .unwrap();
    fs::write(p.root.join("owned.rs"), "pub struct Packet { pub words: [u32;4] } pub fn nonuniform()->u32 { let packet=Packet { words:[1,2,3,4] }; let next=packet; next.words[0] }").unwrap();
    p.refresh().unwrap();
    ProgramVerificationSession::new_program_prepared(
        "verifying \"owned.rs\"; fn nonuniform() -> u32 { ensures result == 1u32; }",
        p.prepared().unwrap(),
    )
    .unwrap();
    fs::write(p.root.join("owned.rs"), "pub struct Packet { pub words: [u32;4] } pub fn invalid()->u32 { let packet=Packet { words:[1;4] }; let next=packet; packet.words[0] + next.words[0] }").unwrap();
    fs::remove_file(p.artifact("owned.rs")).unwrap();
    let error = p.refresh().unwrap_err();
    assert!(!error.contains("panicked"), "{error}");
    assert!(!p.artifact("owned.rs").exists());
}

const CHARON_STATE_SIDECAR: &str = include_str!("../design/charon-trial/array-states/states.click");
fn charon_state_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/array-states");
    fs::write(p.root.join("borrow.click"), CHARON_STATE_SIDECAR).unwrap();
    p
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn charon_array_states_check_computed_lanes_and_copy_independence() {
    let p = charon_state_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_STATE_SIDECAR, &prepared).unwrap();
    for (head, before, after) in [
        (
            "fn source_write(",
            "ensures result == a;",
            "ensures result == 99u32;",
        ),
        (
            "fn target_write(",
            "ensures result == b;",
            "ensures result != b;",
        ),
        (
            "fn neighbors(",
            "ensures result == 28u32;",
            "ensures result == 29u32;",
        ),
        (
            "fn computed_move(",
            "ensures result == b ^ 1u32;",
            "ensures result == b;",
        ),
    ] {
        let invalid = CHARON_STATE_SIDECAR.replace(before, after);
        assert_ne!(invalid, CHARON_STATE_SIDECAR);
        assert!(verify_rust_proof_after(&invalid, &prepared, head).is_err());
    }
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn charon_array_states_cli_tools_recheck_expanded_certificates() {
    let p = charon_state_project();
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    for claim in [
        "ensures result == b ^ 1u32;",
        "ensures result == a;",
        "fn target_write(a: u32, b: u32) -> u32 {\n    ‸ensures result == b;",
        "fn sparse(a: u32, b: u32) -> u32 {\n    ‸ensures result == b;",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}
#[test]
#[ignore = "requires the separately built pinned Charon/compiler"]
fn charon_array_states_live_refresh() {
    let p = charon_state_project();
    p.refresh().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_STATE_SIDECAR, p.prepared().unwrap())
        .unwrap();
}

const CHARON_OPERATOR_SIDECAR: &str =
    include_str!("../design/charon-trial/assignment-operators/operators.click");
fn charon_operator_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/assignment-operators");
    fs::write(p.root.join("borrow.click"), CHARON_OPERATOR_SIDECAR).unwrap();
    p
}

#[test]
#[cfg(not(feature = "fast-gate"))]
fn charon_local_record_receiver_requirements_replay() {
    let p = charon_operator_project();
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures result == ((a * 2u32 % 7u32) ^ (b * 2u32 % 7u32)); }"),
            "--in-place",
        ],
    );
    let expanded = fs::read_to_string(p.root.join("borrow.click")).unwrap();
    let (_, local) = expanded.split_once("fn local(").unwrap();
    assert!(local.contains("words.0[0]"), "{local}");
    assert!(!local.contains("struct U32X4"), "{local}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 39 s, over the gate's per-test budget (2026-10-06)"]
fn charon_assignment_operators_check_lanes_panic_obligations_and_authority() {
    let p = charon_operator_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_OPERATOR_SIDECAR, &prepared).unwrap();
    for owner in ["mul_assign", "rem_assign", "add_assign", "local"] {
        verify_rust_function(CHARON_OPERATOR_SIDECAR, &prepared, owner).unwrap();
    }
    for (owner, before, after) in [
        ("mul_assign", "old(self.0[0]) * rhs", "old(self.0[0]) + rhs"),
        (
            "rem_assign",
            "old(self.0[3]) % quotient",
            "old(self.0[2]) % quotient",
        ),
        (
            "add_assign",
            "ensures other.0[0] == old(other.0[0]);",
            "ensures other.0[0] == 0u32;",
        ),
        (
            "rem_assign",
            "requires quotient != 0u32;",
            "requires quotient == 0u32;",
        ),
        ("mul_assign", "owns self.0[0..4];", "views self.0[0..4];"),
        ("add_assign", "views other.0[0..4];", "views other.0[1..4];"),
        (
            "mul_assign",
            "requires to_integer(self.0[0]) * to_integer(rhs) <= 4294967295;",
            "requires rhs == 2u32; requires self.0[0] == 4294967295u32;",
        ),
        ("local", "(b * 2u32 % 7u32)", "(b * 2u32 % 3u32)"),
        ("local", "(a * 2u32 % 7u32)", "(a * 2u32)"),
    ] {
        let invalid = CHARON_OPERATOR_SIDECAR.replace(before, after);
        assert_ne!(invalid, CHARON_OPERATOR_SIDECAR);
        let error = verify_rust_function(&invalid, &prepared, owner)
            .expect_err("the changed function must reject the mutation");
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{before}: {}",
            error.message()
        );
        assert!(
            !error.message().contains("budget exhausted"),
            "{before}: {}",
            error.message()
        );
    }
}

const CHARON_MULTIPLY_SIDECAR: &str =
    include_str!("../design/charon-trial/symbolic-multiply/probe.click");
fn charon_multiply_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/symbolic-multiply");
    fs::write(p.root.join("borrow.click"), CHARON_MULTIPLY_SIDECAR).unwrap();
    p
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn charon_symbolic_multiply_checks_general_safety_and_full_width_boundaries() {
    let p = charon_multiply_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_MULTIPLY_SIDECAR, &prepared).unwrap();
    let premise = "requires rhs == 0u32 or x <= 4294967295u32 / rhs;";
    for requirements in [
        "requires rhs == 0u32; requires x == 4294967295u32;",
        "requires rhs == 1u32; requires x == 4294967295u32;",
        "requires rhs == 2u32; requires x <= 2147483647u32;",
        "requires rhs == 4294967295u32; requires x == 1u32;",
    ] {
        let valid = CHARON_MULTIPLY_SIDECAR.replace(premise, requirements);
        ProgramVerificationSession::new_program_prepared(&valid, &prepared).unwrap();
    }
    for requirements in [
        "",
        "requires rhs == 2u32; requires x == 4294967295u32;",
        // At this boundary, every multiplier of at least two overflows.
        "requires 2u32 <= rhs; requires x == 2147483648u32;",
    ] {
        let invalid = CHARON_MULTIPLY_SIDECAR.replace(premise, requirements);
        assert!(
            ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err(),
            "{requirements}"
        );
    }
    let invalid =
        CHARON_MULTIPLY_SIDECAR.replace("ensures result == x * rhs;", "ensures result == x + rhs;");
    assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 0.9s in the parallel gate"]
fn charon_symbolic_multiply_tools_recheck_the_unreachable_path_certificate() {
    let p = charon_multiply_project();
    for command in ["verify", "profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures result == x * rhs;\n} ‸by {"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 72 s, over the gate's per-test budget (2026-10-06)"]
fn charon_assignment_operators_cli_tools_recheck_expanded_certificates() {
    let p = charon_operator_project();
    // Profile checks every original proof; the final verify below checks all
    // expanded claims together, without rechecking the fixture after each edit.
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    for claim in [
        "ensures self.0[3] == old(self.0[3]) * rhs;\n    } ‸by {",
        "ensures other.0[3] == old(other.0[3]);\n    } ‸by {",
        "ensures words.0[0] == old(words.0[0]) % divisor;",
        "ensures result == ((a * 2u32 % 7u32) ^ (b * 2u32 % 7u32)); }",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}
#[test]
#[ignore = "requires the separately built pinned Charon/compiler"]
fn charon_assignment_operators_live_refresh_and_source_semantics() {
    let p = charon_operator_project();
    p.refresh().unwrap();
    ProgramVerificationSession::new_program_prepared(
        CHARON_OPERATOR_SIDECAR,
        p.prepared().unwrap(),
    )
    .unwrap();
    for source in [
        "pub struct S(pub u32); impl core::ops::AddAssign<S> for S { fn add_assign(&mut self, rhs:S) { self.0 += rhs.0; } }",
        "pub struct S<T>(pub T); impl<T> core::ops::AddAssign<T> for S<T> { fn add_assign(&mut self, rhs:T) { self.0 = rhs; } }",
        "pub struct S(pub u32); trait AddAssign { fn add_assign(&mut self, rhs:u32); } impl AddAssign for S { fn add_assign(&mut self, rhs:u32) { self.0 = rhs; } }",
        "pub struct S(pub u32); impl core::ops::AddAssign<&S> for S { fn add_assign(&mut self, rhs:&S) { rhs.0 = self.0; } }",
        "pub struct S(pub u32); impl core::ops::AddAssign<u32> for S { fn add_assign(&mut self, rhs:u32) { self.0 = rhs; } } pub fn S_add_assign_u32(x:&mut S, rhs:u32) { x.0 = rhs; }",
    ] {
        fs::write(p.root.join("operators.rs"), source).unwrap();
        let old_artifact = fs::read(p.artifact("operators.rs")).unwrap();
        let old_lock = fs::read(p.lock_file()).unwrap();
        let error = p.refresh().unwrap_err();
        assert!(!error.contains("panicked"), "{error}");
        assert_eq!(fs::read(p.artifact("operators.rs")).unwrap(), old_artifact);
        assert_eq!(fs::read(p.lock_file()).unwrap(), old_lock);
    }
    // Same trait and owner, different RHS identities. Neither body performs addition.
    fs::write(p.root.join("operators.rs"), "pub struct S(pub u32); impl core::ops::AddAssign<u32> for S { fn add_assign(&mut self, rhs:u32) { self.0 = rhs; } } impl core::ops::AddAssign<&S> for S { fn add_assign(&mut self, rhs:&S) { self.0 = rhs.0; } } pub fn scalar(x:&mut S, rhs:u32) { *x += rhs; } pub fn borrowed(x:&mut S, rhs:&S) { *x += rhs; }").unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = r#"verifying "operators.rs";
impl AddAssign<u32> for S { fn add_assign(&mut self, rhs: u32) { owns self.0; ensures self.0 == rhs; } }
impl AddAssign<&S> for S { fn add_assign(&mut self, rhs: &S) { requires separate(memory(self.0), memory(rhs.0)); views rhs.0; owns self.0; ensures self.0 == old(rhs.0); ensures rhs.0 == old(rhs.0); } }
fn scalar(x: &mut S, rhs: u32) { owns x.0; ensures x.0 == rhs; }
fn borrowed(x: &mut S, rhs: &S) { requires separate(memory(x.0), memory(rhs.0)); views rhs.0; owns x.0; ensures x.0 == old(rhs.0); }
"#;
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    let false_math = sidecar.replace(
        "ensures self.0 == rhs;",
        "ensures self.0 == old(self.0) + rhs;",
    );
    assert!(ProgramVerificationSession::new_program_prepared(&false_math, &prepared).is_err());
}

const CHARON_ITERATION_SIDECAR: &str =
    include_str!("../design/charon-trial/array-iteration/iteration.click");
fn charon_iteration_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/array-iteration");
    fs::write(p.root.join("borrow.click"), CHARON_ITERATION_SIDECAR).unwrap();
    p
}
/// An array or slice iterator's `next` binds the loop variable itself, as a
/// range's does, or only advances when a `Some(_)` arm binds nothing: the
/// `Option` MIR returns, its tag test, and the temporary that holds it are
/// gone wherever only the element is read.
#[test]
fn charon_array_loops_bind_their_variable_without_an_option() {
    use click::languages::rust::schema::{MirStatement, Type};
    let p = charon_iteration_project();
    let prepared = p.prepared().unwrap();
    let mut nexts = 0;
    let mut bound = 0;
    for function in &prepared.export().functions {
        let Some(mir) = &function.mir else { continue };
        assert!(
            !mir.locals
                .iter()
                .any(|local| matches!(local.value_type, Type::SharedArrayOption { .. })),
            "{}",
            function.name
        );
        for statement in mir.blocks.iter().flat_map(|block| &block.statements) {
            if let MirStatement::SharedArrayNext {
                option,
                payload,
                taken,
                ..
            } = statement
            {
                nexts += 1;
                assert_eq!(option, &None, "{}: {statement:?}", function.name);
                // A `Some(_)` arm binds nothing, so only a yielding `next`
                // may bind a value.
                assert!(
                    payload.is_none() || *taken == Some(true),
                    "{}: {statement:?}",
                    function.name
                );
                bound += usize::from(payload.is_some());
            }
        }
    }
    assert!(nexts > 0 && bound > 0);
}
/// A source name bound in two `Some(word)` arms, or by a shadowing `let`, is
/// two declarations, each spelled as the source spells it, as C's are: a
/// proof's `word` is the live one, and `ordered.statement(3).local(word)` or
/// `ordered.local(5)` names the second wherever both are written.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.4s in the parallel gate"]
fn charon_repeated_source_names_are_distinct_declarations() {
    let p = charon_iteration_project();
    let prepared = p.prepared().unwrap();
    let mir = prepared
        .export()
        .functions
        .iter()
        .find(|function| function.name == "ordered")
        .and_then(|function| function.mir.as_ref())
        .unwrap();
    assert_eq!(
        mir.spellings.values().collect::<Vec<_>>(),
        ["word", "word"],
        "{:?}",
        mir.spellings
    );
    let proof = "fn ordered(a: u32, b: u32) -> u32 {
    ensures result == ((a << 1u32) ^ b);
} by {
    step_until(assignment(first, 0).entry);
    have *word == a;
    step_until(assignment(second, 0).entry);
    have *word == b;
    have *ordered.statement(3).local(word) == b;
    have *ordered.local(5) == b;
}";
    let before = "fn ordered(a: u32, b: u32) -> u32 {
    ensures result == ((a << 1u32) ^ b);
}";
    assert!(CHARON_ITERATION_SIDECAR.contains(before));
    let sidecar = CHARON_ITERATION_SIDECAR.replace(before, proof);
    verify_rust_function(&sidecar, &prepared, "ordered").unwrap();
    // A shadowing `let`: past it, `x` is the second binding.
    verify_rust_function(CHARON_ITERATION_SIDECAR, &prepared, "shadowed").unwrap();
    let shadowed = CHARON_ITERATION_SIDECAR.replacen(
        "have x == (a & 7u32) + 1u32;",
        "have x == (a & 7u32);",
        1,
    );
    assert_ne!(shadowed, CHARON_ITERATION_SIDECAR);
    verify_rust_function(&shadowed, &prepared, "shadowed")
        .expect_err("the shadowed `x` must not be the live one");
    for (before, after) in [
        // The second arm's `word` is the live one, not the first.
        ("have *word == b;", "have *word == a;"),
        (
            "have *ordered.statement(3).local(word) == b;",
            "have *ordered.statement(3).local(word) == a;",
        ),
        // The first arm's `word` has ended.
        (
            "have *ordered.local(5) == b;",
            "have *ordered.local(3) == a;",
        ),
    ] {
        let invalid = sidecar.replacen(before, after, 1);
        assert_ne!(invalid, sidecar);
        verify_rust_function(&invalid, &prepared, "ordered")
            .expect_err(&format!("`{before}` -> `{after}` must fail"));
    }
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 7s in the parallel gate"]
fn charon_shared_iteration_checks_order_moves_empty_arrays_and_read_authority() {
    let p = charon_iteration_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_ITERATION_SIDECAR, &prepared).unwrap();
    verify_rust_function(CHARON_ITERATION_SIDECAR, &prepared, "signed").unwrap();
    for (owner, before, after) in [
        (
            "borrowed",
            "ensures result == 4u32;",
            "ensures result == 3u32;",
        ),
        (
            "ordered",
            "ensures result == ((a << 1u32) ^ b);",
            "ensures result == ((b << 1u32) ^ a);",
        ),
        (
            "moved",
            "ensures result == (a ^ b);",
            "ensures result == a;",
        ),
        (
            "signed",
            "ensures result == old(words[0]);",
            "ensures result == old(words[1]);",
        ),
        // Counting iterator entries needs no element load; check the
        // function that actually dereferences the first element.
        ("signed", "views words[0..4];", "views words[1..4];"),
    ] {
        let invalid = CHARON_ITERATION_SIDECAR.replace(before, after);
        assert_ne!(invalid, CHARON_ITERATION_SIDECAR);
        let error = verify_rust_function(&invalid, &prepared, owner)
            .expect_err(&format!("{owner}: the complete mutated function must fail"));
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{owner}: {error}"
        );
        assert!(
            !error.message().contains("budget exhausted"),
            "{owner}: {error}"
        );
    }
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 12 s, over the gate's per-test budget (2026-10-06)"]
fn charon_shared_iteration_cli_tools_recheck_expanded_certificates() {
    let p = charon_iteration_project();
    // Profile checks every original proof; the final verify below checks all
    // expanded claims together, without rechecking the fixture after each edit.
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    for claim in [
        "fn borrowed(words: &[u32; 4]) -> u32 {\n    views words[0..4];\n    ‸ensures result == 4u32;",
        "ensures result == (a ^ b);",
        "ensures result == ((a << 1u32) ^ b);",
        "ensures result == old(words[0]);",
        "ensures result == 0u32;",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}
#[test]
#[ignore = "requires the separately built pinned Charon/compiler"]
fn charon_shared_iteration_live_refresh_and_rejected_protocols() {
    let p = charon_iteration_project();
    p.refresh().unwrap();
    ProgramVerificationSession::new_program_prepared(
        CHARON_ITERATION_SIDECAR,
        p.prepared().unwrap(),
    )
    .unwrap();
    for source in [
        "pub fn bad(words: &mut [u32;4]) { for word in words.iter_mut() { *word = 0; } }",
        "pub fn bad(words: [u32;4])->u32 { let mut x=0; for word in words { x ^= word; } x }",
        "pub fn bad(words: &[u32;4])->u32 { let mut x=0; for word in words.iter().rev() { x ^= *word; } x }",
        "pub fn bad(words: &[u32;4]) { for word in words { *word = 0; } }",
    ] {
        fs::write(p.root.join("iteration.rs"), source).unwrap();
        let old_artifact = fs::read(p.artifact("iteration.rs")).unwrap();
        let old_lock = fs::read(p.lock_file()).unwrap();
        let error = p.refresh().unwrap_err();
        assert!(!error.contains("panicked"), "{error}");
        assert_eq!(fs::read(p.artifact("iteration.rs")).unwrap(), old_artifact);
        assert_eq!(fs::read(p.lock_file()).unwrap(), old_lock);
    }
}

const CHARON_FIELDS_SOURCE: &str = include_str!("../design/charon-trial/array-fields/fields.rs");
const CHARON_FIELDS_SIDECAR: &str =
    include_str!("../design/charon-trial/array-fields/fields.click");
fn charon_fields_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/array-fields");
    fs::write(p.root.join("borrow.click"), CHARON_FIELDS_SIDECAR).unwrap();
    p
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn charon_shared_reference_signature_mismatch_displays_constness() {
    let p = charon_fields_project();
    let prepared = p.prepared().unwrap();
    let missing_const = CHARON_FIELDS_SIDECAR.replacen("state: &Lanes", "state: &mut Lanes", 1);
    let error = match ProgramVerificationSession::new_program_prepared(&missing_const, &prepared) {
        Ok(_) => panic!("a Rust shared reference requires a const pointer"),
        Err(error) => error,
    };
    assert!(
        error
            .message()
            .contains(".click has `struct Lanes *state`, C has `const struct Lanes *state`"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.1s in the parallel gate"]
fn charon_array_fields_check_bounds_authority_and_frames() {
    let p = charon_fields_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_FIELDS_SIDECAR, &prepared).unwrap();
    // Check the changed functions, including every claim and path. The full
    // original check above already covers the unchanged function bodies.
    for (owners, invalid) in [
        (
            &["read", "tuple_read"][..],
            CHARON_FIELDS_SIDECAR.replace("requires index < 4u64;", "requires index == 4u64;"),
        ),
        (
            &["byte_read"][..],
            CHARON_FIELDS_SIDECAR
                .replace("requires index < 7u64;", "requires index == 4294967296u64;"),
        ),
        (
            &["read", "borrowed_first"][..],
            CHARON_FIELDS_SIDECAR.replace("views state.values[0..4];", ""),
        ),
        (
            &["write"][..],
            CHARON_FIELDS_SIDECAR.replace("owns state.values[0..4];", "views state.values[0..4];"),
        ),
        (
            &["write"][..],
            CHARON_FIELDS_SIDECAR.replace(
                "ensures state.values[index] == value;",
                "ensures state.values[index] != value;",
            ),
        ),
        (
            &["tuple_read"][..],
            CHARON_FIELDS_SIDECAR.replace(
                "result == old(state.0[index])",
                "result != old(state.0[index])",
            ),
        ),
    ] {
        assert_ne!(invalid, CHARON_FIELDS_SIDECAR);
        assert!(
            owners
                .iter()
                .any(|owner| verify_rust_function(&invalid, &prepared, owner).is_err())
        );
    }
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn charon_array_fields_cli_tools_recheck_borrowed_field_certificates() {
    let p = charon_fields_project();
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    for claim in [
        "ensures result == old(state.values[index]);",
        "ensures state.marker == old(state.marker);\n} ‸by {",
        "ensures result == old(state.values[0]);",
        "ensures result == old(state.bytes[0]);",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}
#[test]
#[ignore = "requires the separately built pinned Charon/compiler"]
fn charon_array_fields_live_refresh_and_compiler_rejections() {
    let p = charon_fields_project();
    p.refresh().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_FIELDS_SIDECAR, p.prepared().unwrap())
        .unwrap();
    for source in [
        "pub struct A { pub values:[u16;4] } pub fn bad(x:&A)->u16 { x.values[0] }",
        "#[repr(C,packed)] pub struct A { pub values:[u32;4] } pub fn bad(x:&A)->u32 { x.values[0] }",
        "pub struct A { pub values:[u32;4] } pub fn bad(x:&A) { x.values[0]=1; }",
    ] {
        fs::remove_file(p.artifact("fields.rs")).unwrap();
        fs::write(p.root.join("fields.rs"), source).unwrap();
        let error = p.refresh().unwrap_err();
        assert!(!error.contains("panicked"), "{error}");
        assert!(!p.artifact("fields.rs").exists());
        fs::write(p.root.join("fields.rs"), CHARON_FIELDS_SOURCE).unwrap();
        p.refresh().unwrap();
    }
}

const CHARON_ARITHMETIC_SIDECAR: &str =
    include_str!("../design/charon-trial/arithmetic/arithmetic.click");
fn charon_arithmetic_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/arithmetic");
    fs::write(p.root.join("borrow.click"), CHARON_ARITHMETIC_SIDECAR).unwrap();
    p
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn charon_checksum_arithmetic_checks_panic_bounds_and_full_width_values() {
    let p = charon_arithmetic_project();
    let prepared = p.prepared().unwrap();
    // Check these symbolic claims once; the concrete and hostile cases below
    // select their own function instead of rechecking the whole example.
    for name in ["high_bit", "remainder_word", "wide_left"] {
        verify_rust_function(CHARON_ARITHMETIC_SIDECAR, &prepared, name).unwrap();
    }
    for claim in [
        "fn reduce(value: u32) -> u32 { requires value == 4294967295u32; ensures result == 224u32; }",
        "fn wide_quotient(value: usize, divisor: usize) -> usize { requires value == 18446744073709551615u64; requires divisor == 1u64; ensures result == 18446744073709551615u64; }",
        "fn wide_left(value: usize, count: usize) -> usize { requires value == 18446744073709551615u64; requires count == 1u64; ensures result == 18446744073709551614u64; }",
        "fn wide_right(value: usize, count: usize) -> usize { requires value == 18446744073709551615u64; requires count == 63u64; ensures result == 1u64; }",
        "fn word_right(value: u16, count: usize) -> u16 { requires value == 65535; requires count == 15u64; ensures result == 1; }",
        "fn shifted_byte(value: u8, count: u32) -> u8 { requires value == 128; requires count == 1u32; ensures result == 0; }",
        "fn conditional_divide(value: u32, divisor: u32, skip: bool) -> u32 { requires skip == true; requires divisor == 0u32; ensures result == 0u32; }",
    ] {
        let claim = format!("verifying \"arithmetic.rs\"; {claim}");
        ProgramVerificationSession::new_program_prepared(&claim, &prepared).unwrap();
    }
    for (owner, invalid) in [
        (
            "add_byte",
            CHARON_ARITHMETIC_SIDECAR.replace("requires sum <= 4294967040u32;", ""),
        ),
        (
            "shifted_byte",
            CHARON_ARITHMETIC_SIDECAR.replace("requires count < 8u32;", "requires count == 8u32;"),
        ),
        (
            "wide_left",
            CHARON_ARITHMETIC_SIDECAR
                .replace("requires count < 64u64;", "requires count == 64u64;"),
        ),
        (
            "signed_count",
            CHARON_ARITHMETIC_SIDECAR.replace(
                "requires 0 <= count and count < 32;",
                "requires count == -1;",
            ),
        ),
        (
            "quotient",
            CHARON_ARITHMETIC_SIDECAR
                .replace("requires divisor != 0u32;", "requires divisor == 0u32;"),
        ),
        (
            "wide_quotient",
            CHARON_ARITHMETIC_SIDECAR
                .replace("requires divisor != 0u64;", "requires divisor == 0u64;"),
        ),
        (
            "reduce",
            CHARON_ARITHMETIC_SIDECAR.replace("value % 65521u32", "value % 65519u32"),
        ),
        (
            "pack",
            CHARON_ARITHMETIC_SIDECAR.replace("((high << 16) | low)", "((high << 15) | low)"),
        ),
    ] {
        assert_ne!(invalid, CHARON_ARITHMETIC_SIDECAR);
        let error = verify_rust_function(&invalid, &prepared, owner)
            .expect_err(&format!("{owner}: the complete mutated function must fail"));
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{owner}: {error}"
        );
        assert!(
            !error.message().contains("budget exhausted"),
            "{owner}: {error}"
        );
    }
    for count in [64u64, 4294967296, u64::MAX] {
        let claim = format!(
            "verifying \"arithmetic.rs\"; fn wide_left(value: usize, count: usize) -> usize {{ requires value == 0u64; requires count == {count}u64; ensures result == 0u64; }}"
        );
        let error = ProgramVerificationSession::new_program_prepared(&claim, &prepared)
            .err()
            .expect("invalid shift accepted");
        assert!(
            error.message().contains("Rust shl panic check"),
            "{}",
            error.message()
        );
    }
}
#[test]
#[ignore = "requires the separately built pinned Charon/compiler"]
fn charon_checksum_arithmetic_live_refresh() {
    let p = charon_arithmetic_project();
    p.refresh().unwrap();
    verify_rust_function(
        CHARON_ARITHMETIC_SIDECAR,
        &p.prepared().unwrap(),
        "high_bit",
    )
    .unwrap();
}

const CHARON_NESTED_SOURCE: &str = include_str!("../design/charon-trial/nested/nested.rs");
const CHARON_NESTED_SIDECAR: &str = include_str!("../design/charon-trial/nested/nested.click");
fn charon_nested_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/nested");
    fs::write(p.root.join("borrow.click"), CHARON_NESTED_SIDECAR).unwrap();
    p
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 14 s, over the gate's per-test budget (2026-10-06)"]
fn charon_nested_chunks_and_array_slices_check_bytes_bounds_and_claims() {
    let p = charon_nested_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_NESTED_SIDECAR, &prepared).unwrap();
    verify_rust_function(CHARON_NESTED_SIDECAR, &prepared, "array_read").unwrap();
    for (owner, invalid) in [
        (
            "array_len",
            CHARON_NESTED_SIDECAR.replace("ensures result == 8u64;", "ensures result == 7u64;"),
        ),
        (
            "array_mut",
            CHARON_NESTED_SIDECAR.replace("ensures result == 9;", "ensures result == 7;"),
        ),
        (
            "array_read",
            CHARON_NESTED_SIDECAR.replace("requires index < 8u64;", "requires index == 8u64;"),
        ),
        (
            "array_read",
            CHARON_NESTED_SIDECAR.replace("ensures result == 7;", "ensures result == 9;"),
        ),
        (
            "nested",
            CHARON_NESTED_SIDECAR.replace("views bytes[0..8];", "views bytes[0..0];"),
        ),
        (
            "nested",
            CHARON_NESTED_SIDECAR.replace("bytes[k] == old(bytes[k])", "bytes[k] == 7"),
        ),
    ] {
        assert_ne!(invalid, CHARON_NESTED_SIDECAR);
        let error = verify_rust_function(&invalid, &prepared, owner)
            .expect_err(&format!("{owner}: the complete mutated function must fail"));
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{owner}: {error}"
        );
        assert!(
            !error.message().contains("budget exhausted"),
            "{owner}: {error}"
        );
    }
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 40 s, over the gate's per-test budget (2026-10-06)"]
fn charon_nested_cli_tools_recheck_expanded_certificates() {
    let p = charon_nested_project();
    // Profile checks every original proof; the final verify below checks all
    // expanded claims together, without rechecking the fixture after each edit.
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    for claim in [
        "ensures forall (k: int32) { 0 <= k and k < 8 implies bytes[k] == old(bytes[k]) };\n} ‸by {",
        "ensures result == 8u64; }",
        "ensures result == 9; }",
        "ensures result == 7;",
        "ensures result == 1000000u64; }",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}
#[test]
#[ignore = "requires the separately built pinned Charon/compiler"]
fn charon_nested_live_refresh_and_rejected_array_borrows() {
    let p = charon_nested_project();
    p.refresh().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_NESTED_SIDECAR, p.prepared().unwrap())
        .unwrap();
    for (source, diagnostic) in [
        (
            "pub fn bad()->u8 { let mut bytes=[7u8;8]; let slice:&[u8]=&bytes; bytes[0]=9; slice[0] }",
            "E0506",
        ),
        (
            "pub fn bad()->u8 { let bytes=[7u8;8]; let slice:&[u8]=&bytes; slice[0]=9; slice[0] }",
            "E0594",
        ),
        (
            "pub fn bad()->usize { let bytes=[7u16;8]; let slice:&[u16]=&bytes; slice.len() }",
            "Rust frontend does not support array unsize pointer/length/type mismatch",
        ),
    ] {
        fs::remove_file(p.artifact("nested.rs")).unwrap();
        fs::write(p.root.join("nested.rs"), source).unwrap();
        let error = p.refresh().expect_err(source);
        assert!(error.contains(diagnostic), "{error}");
        assert!(!p.artifact("nested.rs").exists());
        fs::write(p.root.join("nested.rs"), CHARON_NESTED_SOURCE).unwrap();
        p.refresh().unwrap();
    }

    fs::write(
        p.root.join("nested.rs"),
        r#"pub fn nested_break(n: i32) -> i32 {
    let mut i = 0;
    while i < n {
        let mut j = 0;
        while j < n {
            if j == 2 { break; }
            j += 1;
        }
        i += 1;
    }
    i
}"#,
    )
    .unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let proof = r#"verifying "nested.rs";
fn nested_break(n: i32) -> i32 {
    requires n >= 0;
    ensures result == n;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        maintain by {
            step_until(loop(1).entry);
            loop {
                decreases n - j;
                invariant 0 <= i and i < n;
                invariant 0 <= j and j <= n;
            }
            step_until(loop.back_edge);
        }
    }
}"#;
    verify_rust_function(proof, &prepared, "nested_break").unwrap();
    let invalid = proof.replace("ensures result == n;", "ensures result < n;");
    assert!(verify_rust_function(&invalid, &prepared, "nested_break").is_err());
}

const CHARON_CHUNK_SOURCE: &str = include_str!("../design/charon-trial/chunks/chunks.rs");
const CHARON_CHUNK_SIDECAR: &str = include_str!("../design/charon-trial/chunks/chunks.click");
fn charon_chunk_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/chunks");
    fs::write(p.root.join("borrow.click"), CHARON_CHUNK_SIDECAR).unwrap();
    p
}
/// A chunk loop's `next` binds its chunk itself: the `Option` MIR returns,
/// its tag test and its temporary are gone.
#[test]
fn charon_chunk_loops_bind_their_chunk_without_an_option() {
    use click::languages::rust::schema::{MirStatement, Type};
    let prepared = charon_chunk_project().prepared().unwrap();
    let mut bound = 0;
    for function in &prepared.export().functions {
        let Some(mir) = &function.mir else { continue };
        assert!(
            !mir.locals
                .iter()
                .any(|local| local.value_type == Type::ChunkOption),
            "{}",
            function.name
        );
        for statement in mir.blocks.iter().flat_map(|block| &block.statements) {
            if let MirStatement::ChunkNext {
                option,
                payload,
                taken,
                ..
            } = statement
            {
                assert_eq!(option, &None, "{}: {statement:?}", function.name);
                assert!(
                    payload.is_none() || *taken == Some(true),
                    "{}: {statement:?}",
                    function.name
                );
                bound += usize::from(payload.is_some());
            }
        }
    }
    assert!(bound > 0);
}
/// The imports and the slice spelling a claim about a library iterator
/// needs.
const LIBRARY_CHUNKS: &str = "import click::integer;";

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 12 s, over the gate's per-test budget (2026-10-06)"]
fn charon_chunks_check_boundaries_authority_and_false_claims() {
    let p = charon_chunk_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_CHUNK_SIDECAR, &prepared).unwrap();
    verify_rust_function(CHARON_CHUNK_SIDECAR, &prepared, "tail_byte").unwrap();
    for (length, size) in [
        (0u64, 4u64),
        (4, 4),
        (7, 4),
        (8, 4),
        (3, 4),
        (7, u64::MAX),
        (7, 4294967296),
    ] {
        // Each claim follows from `core`'s own `chunks_exact`, `remainder`
        // and `next`, run over the iterator's fields.
        let claim = format!(
            "{LIBRARY_CHUNKS} verifying \"chunks.rs\"; fn tail(bytes: &[u8], size: usize) -> usize {{ requires bytes.len() == {length}u64; requires size == {size}u64; ensures result == {}u64; }} by {{ have size != 0u64; step_until(function.exit); close(); }}",
            length % size
        );
        ProgramVerificationSession::new_program_prepared(&claim, &prepared).unwrap();
    }
    for length in [0u64, 3, 4, 7, 8] {
        let result = if length < 4 { 0 } else { 4 };
        let proof = "step_until(function.exit); close();";
        let claim = format!(
            "{LIBRARY_CHUNKS} verifying \"chunks.rs\"; fn next_len(bytes: &[u8]) -> usize {{ requires bytes.len() == {length}u64; ensures result == {result}u64; }} by {{ {proof} }}"
        );
        ProgramVerificationSession::new_program_prepared(&claim, &prepared).unwrap();
    }
    for length in [1u64, 3, 5, 7] {
        let offset = length - length % 4;
        let tail = length % 4;
        let claim = format!(
            "{LIBRARY_CHUNKS} verifying \"chunks.rs\"; fn tail_byte(bytes: &[u8]) -> u8 {{ requires bytes.len() == {length}u64; views bytes[0..{length}]; ensures result == old(bytes[{offset}]); }} by {{ have bytes.len() % 4u64 == {tail}u64; have bytes.len() - bytes.len() % 4u64 == {offset}u64; step_until(assignment(tail, 0).entry); step(); step(); have tail.len() == {tail}u64; have tail.as_ptr() == bytes.as_ptr() + {offset}u64; step_until(function.exit); close(); }}"
        );
        ProgramVerificationSession::new_program_prepared(&claim, &prepared).unwrap();
    }
    for (owner, invalid) in [
        (
            "tail",
            CHARON_CHUNK_SIDECAR.replace("requires size != 0u64;", "requires size == 0u64;"),
        ),
        (
            "tail",
            CHARON_CHUNK_SIDECAR.replace(
                "ensures result == bytes.len() % size;",
                "ensures result == bytes.len();",
            ),
        ),
        (
            "walk",
            CHARON_CHUNK_SIDECAR.replace(
                "    views bytes[0..bytes.len()];\n",
                "    views bytes[0..0];\n",
            ),
        ),
        (
            "tail_byte",
            CHARON_CHUNK_SIDECAR.replace(
                "requires bytes.len() == 7u64;",
                "requires bytes.len() == 8u64;",
            ),
        ),
        (
            "tail_byte",
            CHARON_CHUNK_SIDECAR
                .replace("ensures result == old(bytes[4]);", "ensures result == 7;"),
        ),
    ] {
        assert_ne!(invalid, CHARON_CHUNK_SIDECAR);
        let error = verify_rust_function(&invalid, &prepared, owner)
            .expect_err(&format!("{owner}: the complete mutated function must fail"));
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{owner}: {error}"
        );
        assert!(
            !error.message().contains("budget exhausted"),
            "{owner}: {error}"
        );
    }
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: expand and replay a chunk iterator proof"]
fn charon_chunk_iterator_fields_expand_and_replay() {
    let prepared = charon_chunk_project().prepared().unwrap();
    let sidecar = CHARON_CHUNK_SIDECAR.replacen(
        "    step_until(loop(0).entry);\n    loop {",
        "    step_until(loop(0).entry);\n    have bytes.len() % 4u64 <= bytes.len();\n    have loop(0).iter.rem.len() == bytes.len() % 4u64;\n    have loop(0).iter.rem.as_ptr() == bytes.as_ptr() + (bytes.len() - bytes.len() % 4u64);\n    loop {",
        1,
    );
    assert_ne!(sidecar, CHARON_CHUNK_SIDECAR);
    let claim = &claims::claim_prepared(&sidecar, &prepared, "};\n} ‸by {");
    let expanded =
        click::surface::expand_program_prepared_claim_source_by_label(&sidecar, &prepared, claim)
            .unwrap();
    assert_ne!(expanded, sidecar);
    assert!(!expanded.contains("<chunk iterator "), "{expanded}");
    assert!(!expanded.contains("__rust_mir"), "{expanded}");
    assert!(!expanded.contains(".temporary("), "{expanded}");
    click::surface::without_implicit_solve_for_claim(claim, || {
        ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
            .map(|_| ())
            .map_err(|error| error.to_string())
    })
    .unwrap_or_else(|error| panic!("{error}\n{expanded}"));
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 21 s, over the gate's per-test budget (2026-10-06)"]
fn charon_chunk_cli_tools_recheck_expanded_certificates() {
    let p = charon_chunk_project();
    // Profile checks every original proof; the final verify below checks all
    // expanded claims together, without rechecking the fixture after each edit.
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    for claim in [
        "ensures result == bytes.len() % size;\n} ‸by {",
        "};\n} ‸by {",
        "ensures result == 4u64;\n} ‸by {",
        "ensures result == old(bytes[4]);\n} ‸by {",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}
#[test]
#[ignore = "requires the separately built pinned Charon/compiler"]
fn charon_chunks_live_refresh_and_rejected_protocols() {
    let p = charon_chunk_project();
    p.refresh().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_CHUNK_SIDECAR, p.prepared().unwrap())
        .unwrap();
    for (source, diagnostic) in [
        (
            "pub fn bad(x:&[u8]) { let chunks=x.chunks_exact(4); for chunk in chunks { chunk[0]=7; } }",
            "E0594",
        ),
        (
            "pub fn bad(x:&[u8])->usize { let chunks=x.chunks_exact(4); for chunk in chunks { let a=chunk[0]; } chunks.remainder().len() }",
            "E0382",
        ),
        (
            "pub fn bad(x:&[u16])->usize { x.chunks_exact(4).remainder().len() }",
            "Rust frontend does not support",
        ),
        (
            "pub fn bad(x:&[u8]) { for chunk in x.chunks_exact(4).rev() { let a=chunk[0]; } }",
            "Rust frontend does not support",
        ),
    ] {
        fs::remove_file(p.artifact("chunks.rs")).unwrap();
        fs::write(p.root.join("chunks.rs"), source).unwrap();
        let error = p.refresh().unwrap_err();
        assert!(error.contains(diagnostic), "{error}");
        assert!(!p.artifact("chunks.rs").exists());
        fs::write(p.root.join("chunks.rs"), CHARON_CHUNK_SOURCE).unwrap();
        p.refresh().unwrap();
    }
}

const CHARON_SLICE_SOURCE: &str = include_str!("../design/charon-trial/slices/slices.rs");
const CHARON_SLICE_SIDECAR: &str = include_str!("../design/charon-trial/slices/slices.click");
fn charon_slice_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/slices");
    fs::write(p.root.join("borrow.click"), CHARON_SLICE_SIDECAR).unwrap();
    p
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 6s in the parallel gate"]
fn charon_slices_preserve_metadata_permissions_and_cleanup() {
    let p = charon_slice_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_SLICE_SIDECAR, &prepared).unwrap();
    // Check the changed functions, including every claim and path. The full
    // original check above already covers the unchanged function bodies.
    for (owners, invalid) in [
        (
            &["length"][..],
            CHARON_SLICE_SIDECAR.replace("ensures result == bytes.len();", "ensures result == 0;"),
        ),
        (
            &["write_read"][..],
            CHARON_SLICE_SIDECAR
                .replace("ensures result == value;", "ensures result == value + 1;"),
        ),
        (
            &["guarded_read"][..],
            CHARON_SLICE_SIDECAR.replace(
                "ensures value[0] == old(value[0]);",
                "ensures value[0] == 7;",
            ),
        ),
        (
            &["read", "write", "alias", "write_read", "guarded_read"][..],
            CHARON_SLICE_SIDECAR.replace("    requires index < bytes.len();\n", ""),
        ),
        (
            &["read", "write", "alias", "write_read", "guarded_read"][..],
            CHARON_SLICE_SIDECAR.replace(
                "    requires index < bytes.len();",
                "    requires index == bytes.len();",
            ),
        ),
        (
            &["read", "write", "alias", "write_read", "guarded_read"][..],
            CHARON_SLICE_SIDECAR.replace(
                "    requires index < bytes.len();",
                "    requires index == 4294967296u64;",
            ),
        ),
        (
            &["read", "write", "alias", "write_read", "guarded_read"][..],
            CHARON_SLICE_SIDECAR.replace("    requires bytes.len() <= 2147483647u64;\n", ""),
        ),
        (
            &["read", "guarded_read"][..],
            CHARON_SLICE_SIDECAR.replace(
                "    views bytes[0..bytes.len()];\n",
                "    views bytes[0..0];\n",
            ),
        ),
        (
            &["write", "alias", "write_read"][..],
            CHARON_SLICE_SIDECAR.replace(
                "    owns bytes[0..bytes.len()];\n",
                "    views bytes[0..0];\n",
            ),
        ),
    ] {
        assert!(
            owners
                .iter()
                .any(|owner| verify_rust_function(&invalid, &prepared, owner).is_err()),
            "accepted {invalid}"
        );
    }
    // Contract owns/views composition already establishes byte separation.
    let composed = CHARON_SLICE_SIDECAR.replace(
        "    requires separate(memory(value[0..1]), memory(bytes[0..bytes.len()]));\n",
        "",
    );
    ProgramVerificationSession::new_program_prepared(&composed, &prepared).unwrap();
    // Metadata alone requires no memory resource, including empty and very large slices.
    for length in [0u64, 8, 1024, 1_000_000, u64::MAX] {
        let claim = format!(
            "verifying \"slices.rs\"; fn length(bytes: &[u8]) -> usize {{ requires bytes.len() == {length}u64; ensures result == {length}u64; }}"
        );
        ProgramVerificationSession::new_program_prepared(&claim, &prepared).unwrap();
    }
}
#[cfg(not(feature = "fast-gate"))]
/// A Rust overflow check accepts the Integer reading of its condition: the
/// requirement `x <= MAX - y`, recorded as `to_integer(x) <= MAX -
/// to_integer(y)`, is the native check `x <= MAX - y` because the machine
/// difference is in range. A bound that leaves `y` free is refused, and the
/// refusal names, as its goal, the condition the implicit `solve` tried, over
/// the function's operands with the machine difference read as an Integer,
/// not the assertion's false-path obligation `0 == 1`.
/// (A bound one short, `x <= 18446744073709551614u64 - y`, is an exact
/// `Integer` difference too, so it implies the check.)
#[test]
fn charon_refused_panic_check_names_its_condition() {
    let p = Project::new("pub fn add(x: usize, y: usize) -> usize {\n    x + y\n}\n");
    let sidecar = |requirement: &str| {
        format!(
            "verifying \"borrow.rs\";\nfn add(x: usize, y: usize) -> usize {{\n    requires {requirement};\n    ensures result == x + y;\n}}\n"
        )
    };
    fs::write(
        p.root.join("borrow.click"),
        sidecar("x <= 18446744073709551615u64 - y"),
    )
    .unwrap();
    p.refresh().unwrap();
    let output = p.cli(&["verify"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    fs::write(
        p.root.join("borrow.click"),
        sidecar("x <= 18446744073709551614u64 - y"),
    )
    .unwrap();
    let output = p.cli(&["verify"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    fs::write(
        p.root.join("borrow.click"),
        sidecar("x <= 18446744073709551615u64"),
    )
    .unwrap();
    let output = p.cli(&["verify"]);
    assert!(!output.status.success());
    let error = String::from_utf8(output.stderr).unwrap();
    assert!(error.contains("Rust add panic check"), "{error}");
    assert!(!error.contains("goal: 0 == 1"), "{error}");
    assert!(
        error.contains("goal: x <= to_integer(18446744073709551615u64 - y)"),
        "{error}"
    );
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn charon_slice_failure_has_a_focused_trace() {
    // Frozen Rust inputs must use the same checked trace and proof selection
    // as C. Tracing one proof must not execute a failing sibling contract.
    let p = charon_slice_project();
    let source = concat!(
        "verifying \"slices.rs\";\n",
        "fn length(bytes: &[u8]) -> usize { ensures result == 0u64; } by {\n",
        "    step_until(function.exit);\n",
        "    close();\n",
        "}\n",
        "theorem good(x: int32) { ensures x == x by { close(); } }\n",
    );
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let (line, column) = source
        .lines()
        .enumerate()
        .find_map(|(line, text)| text.find("close();").map(|column| (line + 1, column + 1)))
        .expect("the failing proof must contain a written closer");
    let trace_to = format!("{line}:{column}");
    let output = p.cli(&["verify"]);
    assert!(!output.status.success());
    let error = String::from_utf8(output.stderr).unwrap();
    assert!(error.contains("unsuccessful search:"), "{error}");
    assert!(error.contains("--trace-proof length"), "{error}");
    let output = p.cli(&["verify", "--trace-proof", "length", "--trace-to", &trace_to]);
    assert!(!output.status.success());
    let trace = String::from_utf8(output.stderr).unwrap();
    assert!(!trace.contains("typed compiler inputs"), "{trace}");
    assert!(trace.contains("proof trace"), "{trace}");
    assert!(trace.contains(&format!("tactic@{line}")), "{trace}");
    let output = p.cli(&["verify", "--trace-proof", "good"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let trace = String::from_utf8(output.stdout).unwrap();
    assert!(trace.contains("1 selected proof verified"), "{trace}");
    let output = p.cli(&["verify", "--trace-proof", "missing"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("is not a selected proof"));
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn charon_slice_cli_tools_recheck_expanded_certificates() {
    let p = charon_slice_project();
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    for claim in [
        "ensures result == bytes.len();",
        "ensures bytes[index] == value;\n} ‸by {",
        "ensures value[0] == old(value[0]);\n} ‸by {",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}
#[test]
#[ignore = "requires the separately built pinned Charon/compiler"]
fn charon_slices_live_refresh_and_borrow_checking() {
    assert_native_boundary_proof(
        "pub fn length(words: &[u16]) -> usize { words.len() }",
        "verifying \"borrow.rs\"; fn length(words: &[u16]) -> usize { ensures result == words.len(); }",
    );
    let p = charon_slice_project();
    p.refresh().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_SLICE_SIDECAR, p.prepared().unwrap())
        .unwrap();
    for (source, diagnostic) in [
        ("pub fn bad(x:&[u8]) { x[0]=7; }", "E0594"),
        (
            "pub fn bad(x:&mut [u8]) -> u8 { let y=&mut *x; x[0]=7; y[0] }",
            "E0503",
        ),
        (
            "pub fn bad(x:&[bool])->usize { x.len() }",
            "slice elements other than integers",
        ),
    ] {
        fs::remove_file(p.artifact("slices.rs")).unwrap();
        fs::write(p.root.join("slices.rs"), source).unwrap();
        let error = p.refresh().unwrap_err();
        assert!(error.contains(diagnostic), "{error}");
        assert!(!p.artifact("slices.rs").exists());
        fs::write(p.root.join("slices.rs"), CHARON_SLICE_SOURCE).unwrap();
        p.refresh().unwrap();
    }
}

const CHARON_ARRAY_SOURCE: &str =
    include_str!("../design/charon-trial/conversions-arrays/arrays.rs");
const CHARON_ARRAY_SIDECAR: &str =
    include_str!("../design/charon-trial/conversions-arrays/arrays.click");
fn charon_array_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/conversions-arrays");
    fs::write(p.root.join("borrow.click"), CHARON_ARRAY_SIDECAR).unwrap();
    p
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 5s in the parallel gate"]
fn charon_arrays_compose_with_resolved_conversion_and_drop() {
    let p = charon_array_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_ARRAY_SIDECAR, &prepared).unwrap();
    // Check the changed functions, including every claim and path. The full
    // original check above already covers the unchanged function bodies.
    for (owners, invalid) in [
        (
            &["guarded_array"][..],
            CHARON_ARRAY_SIDECAR.replace("ensures result == x;", "ensures result == x + 1;"),
        ),
        (
            &["guarded_array"][..],
            CHARON_ARRAY_SIDECAR.replace("value[0] == old(value[0]);", "value[0] == 7;"),
        ),
        (
            &["large_array", "increment"][..],
            CHARON_ARRAY_SIDECAR.replace("ensures result == 7;", "ensures result == 8;"),
        ),
        (
            &["explicit_array"][..],
            CHARON_ARRAY_SIDECAR.replace("ensures result == 9;", "ensures result == 2;"),
        ),
        (
            &["cast_array"][..],
            CHARON_ARRAY_SIDECAR.replace("ensures result == 1;", "ensures result == 257;"),
        ),
        (
            &["increment", "empty_array"][..],
            CHARON_ARRAY_SIDECAR.replace(
                "value[0] == old(value[0]) + 1;",
                "value[0] == old(value[0]);",
            ),
        ),
        (
            &["guarded_array", "increment", "empty_array"][..],
            CHARON_ARRAY_SIDECAR.replace("    owns value[0..1];\n", "    views value[0..0];\n"),
        ),
        (
            &["increment", "empty_array"][..],
            CHARON_ARRAY_SIDECAR.replace("    requires value[0] < 2147483647;\n", ""),
        ),
    ] {
        assert!(
            owners
                .iter()
                .any(|owner| verify_rust_function(&invalid, &prepared, owner).is_err()),
            "accepted {invalid}"
        );
    }
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn charon_array_cli_tools_recheck_expanded_certificates() {
    let p = charon_array_project();
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    for claim in [
        "ensures value[0] == old(value[0]);\n} ‸by {",
        "fn large_array() -> u8 {\n    ‸ensures result == 7;",
        "fn empty_array(value: &mut i32) {\n    requires value[0] < 2147483647;\n    owns value[0..1];\n    ‸ensures value[0] == old(value[0]) + 1;",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}
#[test]
#[ignore = "requires the separately built pinned Charon/compiler"]
fn charon_arrays_live_refresh_and_rejected_source_shapes() {
    let p = charon_array_project();
    p.refresh().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_ARRAY_SIDECAR, p.prepared().unwrap())
        .unwrap();
    for (source, diagnostic) in [
        ("pub fn bad(x:u32)->u8 { u8::from(x) }", "E0277"),
        (
            "struct Fake; impl Fake { fn from(x:u16)->u32 { x as u32 } } pub fn bad(x:u16)->u32 { Fake::from(x) }",
            "nested or disambiguated source items",
        ),
        ("pub fn bad()->u16 { let x=[7u16;4]; x[0] }", "i32/u8/u32"),
        (
            "pub fn bad()->u32 { let x=[7u32;536870912]; x[0] }",
            "signed-word storage",
        ),
    ] {
        fs::remove_file(p.artifact("arrays.rs")).unwrap();
        fs::write(p.root.join("arrays.rs"), source).unwrap();
        let error = p.refresh().unwrap_err();
        assert!(error.contains(diagnostic), "{error}");
        assert!(!p.artifact("arrays.rs").exists());
        fs::write(p.root.join("arrays.rs"), CHARON_ARRAY_SOURCE).unwrap();
        p.refresh().unwrap();
    }
}

const CHARON_LOOP_SOURCE: &str = include_str!("../design/charon-trial/borrowed-loop/loop.rs");
const PLAIN_RECORD_LOOP_PROOF: &str =
    include_str!("../design/charon-trial/plain-record-loop/loop.click");

fn plain_record_loop_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/plain-record-loop");
    fs::write(p.root.join("borrow.click"), PLAIN_RECORD_LOOP_PROOF).unwrap();
    p
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.9s in the parallel gate"]
fn charon_plain_record_loop_proves_symbolic_iterations_and_rejects_false_claims() {
    let p = plain_record_loop_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(PLAIN_RECORD_LOOP_PROOF, &prepared).unwrap();
    for (before, after) in [
        ("ensures result == n;", "ensures result == n + 1;"),
        ("invariant sum == i;", "invariant sum == i + 1;"),
        ("requires 0 <= n and n <= 1000;", "requires n <= 1000;"),
    ] {
        assert!(
            ProgramVerificationSession::new_program_prepared(
                &PLAIN_RECORD_LOOP_PROOF.replace(before, after),
                &prepared,
            )
            .is_err(),
            "accepted {before} -> {after}"
        );
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: plain-record loop proof-tool agreement"]
fn charon_plain_record_loop_tools_recheck_expanded_certificate() {
    let p = plain_record_loop_project();
    for args in [
        vec!["verify"],
        vec![
            "expand",
            "--claim",
            &p.claim("ensures result == n;\n} ‸by {"),
            "--in-place",
        ],
        vec!["verify"],
        vec!["profile"],
    ] {
        let result = p.cli(&args);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
}

const CHUNK_VIEW_LOOP_PROOF: &str =
    include_str!("../design/charon-trial/chunk-view-loop/loop.click");

fn chunk_view_loop_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/chunk-view-loop");
    fs::write(p.root.join("borrow.click"), CHUNK_VIEW_LOOP_PROOF).unwrap();
    p
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn charon_chunk_view_loop_reborrows_shared_subslices_at_symbolic_heads() {
    let p = chunk_view_loop_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHUNK_VIEW_LOOP_PROOF, &prepared).unwrap();
    for (before, after) in [
        ("views bytes[0..16];", "views bytes[0..0];"),
        ("views bytes[0..4];", "views bytes[0..17];"),
        // The chunk iterator's `v` stands where its length says, not a
        // chunk further on.
        (
            "invariant iter.v.as_ptr() == bytes.as_ptr() + (16u64 - iter.v.len());",
            "invariant iter.v.as_ptr() == bytes.as_ptr() + ((16u64 - iter.v.len()) + 4u64);",
        ),
        ("ensures result == 0u32;", "ensures result == 1u32;"),
    ] {
        let invalid = CHUNK_VIEW_LOOP_PROOF.replace(before, after);
        assert_ne!(invalid, CHUNK_VIEW_LOOP_PROOF);
        assert!(
            ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err(),
            "accepted {before} -> {after}"
        );
    }
}

const SLICE_ITER_PROOF: &str = include_str!("../design/charon-trial/slice-iter/sum.click");

/// A slice iterator is the slice it still covers: each `next()` moves it on
/// by one element, and the loop carries where it stands as an invariant
/// over `iter.as_slice()` and `iter.len()`. No generated local is named.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Charon slice-iterator library model"]
fn charon_slice_iter_sums_bytes_by_its_library_contract() {
    let p = Project::from_fixture("design/charon-trial/slice-iter");
    fs::write(p.root.join("borrow.click"), SLICE_ITER_PROOF).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SLICE_ITER_PROOF, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.message()));
    for (before, after) in [
        // An omitted view defaults to the shared slice's coverage.
        // An explicitly empty view leaves the reads without authority.
        (
            "    views bytes[0..bytes.len()];\n    ensures",
            "    views bytes[0..0];\n    ensures",
        ),
        // The result is the whole sum.
        (
            "ensures to_integer(result) == old(prefix(bytes, bytes.len()));",
            "ensures to_integer(result) == old(prefix(bytes, bytes.len())) + 1;",
        ),
        // The iterator stands where the count says, not one element on.
        (
            "invariant iter.as_slice().as_ptr() == bytes.as_ptr() + (bytes.len() - iter.len());",
            "invariant iter.as_slice().as_ptr() == bytes.as_ptr() + ((bytes.len() - iter.len()) + 1u64);",
        ),
        // Each `next()` yields one element.
        (
            "have iter.len() == at(iteration, iter.len()) - 1u64;",
            "have iter.len() == at(iteration, iter.len()) - 2u64;",
        ),
        // The measure decreases.
        (
            "have iter.len() < at(iteration, iter.len());",
            "have at(iteration, iter.len()) < iter.len();",
        ),
        // `next(&mut iter)` writes the iterator, so the loop head does not
        // read the value it had where the loop was entered: the exit's
        // `iter.len() == 0` says nothing about the input's length.
        (
            "    have loop(0).iter.len() == 0u64;\n",
            "    have loop(0).iter.len() == 0u64;\n    have bytes.len() == 0u64;\n",
        ),
    ] {
        let invalid = SLICE_ITER_PROOF.replace(before, after);
        assert_ne!(invalid, SLICE_ITER_PROOF, "{before}");
        assert!(
            ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err(),
            "accepted {before} -> {after}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: expand and replay the slice-iterator proof"]
fn charon_slice_iterator_fields_expand_and_replay() {
    let p = Project::from_fixture("design/charon-trial/slice-iter");
    fs::write(p.root.join("borrow.click"), SLICE_ITER_PROOF).unwrap();
    let prepared = p.prepared().unwrap();
    let claim = &claims::claim_prepared(
        SLICE_ITER_PROOF,
        &prepared,
        "ensures to_integer(result) == old(prefix(bytes, bytes.len()));\n} ‸by {",
    );
    let expanded = click::surface::expand_program_prepared_claim_source_by_label(
        SLICE_ITER_PROOF,
        &prepared,
        claim,
    )
    .unwrap();
    assert_ne!(expanded, SLICE_ITER_PROOF);
    assert!(!expanded.contains("<slice iterator "), "{expanded}");
    assert!(!expanded.contains("__rust_mir"), "{expanded}");
    click::surface::without_implicit_solve_for_claim(claim, || {
        ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
            .map(|_| ())
            .map_err(|error| error.to_string())
    })
    .unwrap_or_else(|error| panic!("{error}\n{expanded}"));
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: slice-iterator library model proof-tool agreement"]
fn charon_slice_iter_tools_recheck_expanded_certificate() {
    let p = Project::from_fixture("design/charon-trial/slice-iter");
    fs::write(p.root.join("borrow.click"), SLICE_ITER_PROOF).unwrap();
    for args in [
        vec!["verify"],
        vec![
            "expand",
            "--claim",
            &p.claim("ensures to_integer(result) == old(prefix(bytes, bytes.len()));\n} ‸by {"),
            "--in-place",
        ],
        vec!["verify"],
        vec!["profile"],
        vec!["audit", "expansion"],
    ] {
        let result = p.cli(&args);
        assert!(
            result.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: shared chunk-loop proof-tool agreement"]
fn charon_chunk_view_loop_tools_recheck_expanded_certificate() {
    let p = chunk_view_loop_project();
    for args in [
        vec!["verify"],
        vec![
            "expand",
            "--claim",
            &p.claim("ensures result == 0u32;\n} ‸by {"),
            "--in-place",
        ],
        vec!["verify"],
        vec!["profile"],
    ] {
        let result = p.cli(&args);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
}

const CHUNK_LANE_PROOF: &str = include_str!("../design/charon-trial/chunk-lane-results/quad.click");

fn chunk_lane_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/chunk-lane-results");
    fs::write(p.root.join("borrow.click"), CHUNK_LANE_PROOF).unwrap();
    p
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 6s in the parallel gate"]
fn charon_chunk_lane_results_survive_local_stores_at_symbolic_heads() {
    let p = chunk_lane_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHUNK_LANE_PROOF, &prepared).unwrap();
    let traced = p.cli(&["verify", "--trace-proof", "quad::load"]);
    assert!(
        traced.status.success(),
        "{}",
        String::from_utf8_lossy(&traced.stderr)
    );
    let trace = String::from_utf8_lossy(&traced.stdout);
    assert!(trace.contains("1 selected proof verified"), "{trace}");
    assert!(!trace.contains("__rust_mir_"), "{trace}");
    for (before, after) in [
        (
            "have lanes.lanes[1] == chunk[1]",
            "have lanes.lanes[1] == chunk[0]",
        ),
        (
            "have lanes.lanes[2] == chunk[2]",
            "have lanes.lanes[2] == chunk[3]",
        ),
        (
            "have lanes.lanes[3] == chunk[3]",
            "have lanes.lanes[3] == chunk[3] + 1u32",
        ),
        (
            "have to_integer(lanes.lanes[0]) == to_integer(chunk[0] as int32)",
            "have to_integer(lanes.lanes[0]) == to_integer(chunk[1] as int32)",
        ),
        (
            "have to_integer(lanes.lanes[3]) == to_integer(chunk[3] as int32)",
            "have to_integer(lanes.lanes[3]) == to_integer(chunk[3] as int32) + 1",
        ),
        ("views bytes[0..16];", "views bytes[0..0];"),
    ] {
        let invalid = CHUNK_LANE_PROOF.replace(before, after);
        assert_ne!(invalid, CHUNK_LANE_PROOF);
        assert!(
            ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err(),
            "accepted {before} -> {after}"
        );
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: chunk lane-result proof-tool agreement"]
fn charon_chunk_lane_results_tools_recheck_expanded_certificate() {
    let p = chunk_lane_project();
    for args in [
        vec!["verify"],
        vec![
            "expand",
            "--claim",
            &p.claim("ensures result == 0u32;\n} ‸by {"),
            "--in-place",
        ],
        vec!["verify"],
        vec!["profile"],
    ] {
        let result = p.cli(&args);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
}

const LOOP_ARRAY_COPY_PROOF: &str =
    include_str!("../design/charon-trial/loop-array-copy/quad.click");

fn loop_array_copy_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/loop-array-copy");
    fs::write(p.root.join("borrow.click"), LOOP_ARRAY_COPY_PROOF).unwrap();
    p
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 8s in the parallel gate"]
fn charon_loop_array_copy_survives_symbolic_heads() {
    let p = loop_array_copy_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(LOOP_ARRAY_COPY_PROOF, &prepared).unwrap();
    for (before, after) in [
        ("have array[1] == chunk[1]", "have array[1] == chunk[0]"),
        ("have array[2] == chunk[2]", "have array[2] == chunk[3]"),
        (
            "have array[3] == chunk[3]",
            "have array[3] == chunk[3] + 1u32",
        ),
        ("views bytes[0..16];", "views bytes[0..0];"),
    ] {
        let invalid = LOOP_ARRAY_COPY_PROOF.replace(before, after);
        assert_ne!(invalid, LOOP_ARRAY_COPY_PROOF);
        assert!(
            ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err(),
            "accepted {before} -> {after}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn charon_loop_array_copy_empty_input_never_reads_uninitialized_storage() {
    let p = loop_array_copy_project();
    let prepared = p.prepared().unwrap();
    let helper = LOOP_ARRAY_COPY_PROOF
        .split_once("fn quad::walk")
        .expect("the sidecar states `walk` after its helper")
        .0;
    let claim = format!(
        "{helper} fn quad::walk(bytes: &[u8]) -> u32 {{ requires bytes.len() == 0u64; ensures result == 0u32; }} by {{ step_until(loop(0).entry); have loop(0).iter.v.len() == 0u64; step_until(function.exit); close(); }}"
    );
    ProgramVerificationSession::new_program_prepared(&claim, &prepared).unwrap();
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: loop-local array copy proof-tool agreement"]
fn charon_loop_array_copy_results_tools_recheck_expanded_certificate() {
    let p = loop_array_copy_project();
    for args in [
        vec!["verify"],
        vec![
            "expand",
            "--claim",
            &p.claim("ensures result == 0u32;\n} ‸by {"),
            "--in-place",
        ],
        vec!["verify"],
        vec!["profile"],
    ] {
        let result = p.cli(&args);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
}

const CHARON_LOOP_SIDECAR: &str = include_str!("../design/charon-trial/borrowed-loop/loop.click");
fn charon_loop_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/borrowed-loop");
    fs::write(p.root.join("borrow.click"), CHARON_LOOP_SIDECAR).unwrap();
    p
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 9s in the parallel gate"]
fn charon_borrowed_loop_checks_restoration_bounds_and_ranking() {
    let p = charon_loop_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_LOOP_SIDECAR, &prepared).unwrap();
    for n in [0, 1, 2147483647] {
        let concrete =
            CHARON_LOOP_SIDECAR.replace("requires n >= 0;", &format!("requires n == {n};"));
        ProgramVerificationSession::new_program_prepared(&concrete, &prepared).unwrap();
    }
    for invalid in [
        CHARON_LOOP_SIDECAR.replace("result == n", "result == n + 1"),
        CHARON_LOOP_SIDECAR.replace("value[0] == old(value[0])", "value[0] == 7"),
        CHARON_LOOP_SIDECAR.replace("requires n >= 0;", "requires n == -1;"),
        CHARON_LOOP_SIDECAR.replace(
            "invariant 0 <= i and i <= n;",
            "invariant 0 <= i and i < n;",
        ),
        CHARON_LOOP_SIDECAR.replace("decreases n - i;", "decreases i;"),
        CHARON_LOOP_SIDECAR.replace("    owns value[0..1];\n", "    views value[0..0];\n"),
        CHARON_LOOP_SIDECAR.replace("step_until(loop(0).entry)", "step_until(loop(99).entry)"),
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn charon_borrowed_loop_cli_expands_checked_loop_certificate() {
    let p = charon_loop_project();
    for command in ["verify", "profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures value[0] == old(value[0]);\n} ‸by {"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
    fs::write(
        p.root.join("borrow.click"),
        CHARON_LOOP_SIDECAR.replace("requires n >= 0;", "requires n == 0;"),
    )
    .unwrap();
    assert_cli(&p, &["verify"]);
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures value[0] == old(value[0]);\n} ‸by {"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}
#[test]
#[ignore = "requires the separately built pinned Charon/compiler"]
fn charon_borrowed_loop_live_refresh_and_rejected_control_flow() {
    let p = charon_loop_project();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_LOOP_SIDECAR, &prepared).unwrap();
    for (source, diagnostic) in [
        (
            CHARON_LOOP_SOURCE.replace(
                "        *slot = i;",
                "        *value = 0;\n        *slot = i;",
            ),
            "E0506",
        ),
        (
            "pub fn guard(n: i32) -> bool { n > 0 } pub fn bad(n: i32) { while guard(n) {} }"
                .into(),
            "conditional while header",
        ),
        (
            "pub fn bad(n:&i32) { let mut i=0; while i<*n { i+=1; } }".into(),
            "pure scalar",
        ),
    ] {
        fs::remove_file(p.artifact("loop.rs")).unwrap();
        fs::write(p.root.join("loop.rs"), source).unwrap();
        let error = p.refresh().unwrap_err();
        assert!(error.contains(diagnostic), "{error}");
        assert!(!p.artifact("loop.rs").exists());
        fs::write(p.root.join("loop.rs"), CHARON_LOOP_SOURCE).unwrap();
        p.refresh().unwrap();
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn charon_trial_checks_arithmetic_and_owned_cleanup_through_shared_engine() {
    let p = charon_project();
    let prepared = p.prepared().unwrap();
    assert!(
        prepared
            .export()
            .functions
            .iter()
            .all(|f| f.mir.is_some() && f.body.is_empty())
    );
    ProgramVerificationSession::new_program_prepared(CHARON_SIDECAR, &prepared).unwrap();
    for invalid in [
        CHARON_SIDECAR.replace("result == x + 1", "result == x + 2"),
        CHARON_SIDECAR.replace("    requires x < 65535;\n", ""),
        CHARON_SIDECAR.replace(
            "fn guarded_increment(x: u16, value: &mut i32, early: bool) -> u16 {\n    requires x < 65535;",
            "fn guarded_increment(x: u16, value: &mut i32, early: bool) -> u16 {",
        ),
        CHARON_SIDECAR.replace("value[0] == old(value[0])", "value[0] == 7"),
        CHARON_SIDECAR.replace("    owns value[0..1];\n", "    views value[0..0];\n"),
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn charon_trial_cli_tools_and_expanded_certificate_agree() {
    let p = charon_project();
    for command in ["verify", "profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures value[0] == old(value[0]);\n} ‸by {"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}
#[test]
fn charon_trial_lock_rejects_source_and_profile_changes() {
    let p = charon_project();
    fs::write(
        p.root.join("trial.rs"),
        format!("{CHARON_SOURCE}\n// changed"),
    )
    .unwrap();
    assert!(
        p.prepared()
            .unwrap_err()
            .contains("differs from its import lock")
    );
    fs::write(p.root.join("trial.rs"), CHARON_SOURCE).unwrap();
    // Restating the default root changes the unit's description.
    let project = fs::read_to_string(p.project_file()).unwrap();
    fs::write(
        p.project_file(),
        project.replacen("\"language\"", "\"root\": \".\", \"language\"", 1),
    )
    .unwrap();
    assert!(
        p.prepared()
            .unwrap_err()
            .contains("does not match its description")
    );
}
#[test]
#[ignore = "requires the separately built pinned Charon/compiler"]
fn charon_function_root_checks_an_unsupported_sibling_only_when_called() {
    let source = r#"pub fn sibling(value: u32) -> u32 {
    let wide: u128 = value as u128;
    (wide >> 4) as u32
}
pub fn selected() -> u32 { 42 }
"#;
    let project = Project::isolated(source);
    fs::write(
        project.project_file(),
        r#"{
  "units": {
    "root_probe": {
      "language": "rust",
      "sources": {"borrow.rs": {}},
      "crate": {
        "name": "root_probe",
        "edition": "2024",
        "features": [],
        "roots": ["root_probe::selected"],
        "files": ["borrow.rs"]
      }
    }
  }
}"#,
    )
    .unwrap();
    let proof = r#"verifying "borrow.rs";
fn root_probe::selected() -> u32 { ensures result == 42u32; }
"#;
    fs::write(project.root.join("borrow.click"), proof).unwrap();

    project.refresh().unwrap();
    let import = project.prepared().unwrap();
    assert_eq!(import.export().functions.len(), 1);
    let (_, verified) = ProgramVerificationSession::new_program_prepared(proof, &import).unwrap();
    assert_eq!(verified.len(), 1);

    let caller = source.replace("{ 42 }", "{ sibling(672) }");
    fs::write(project.root.join("borrow.rs"), caller).unwrap();
    let error = project
        .refresh()
        .expect_err("a called sibling must be lowered");
    assert!(error.contains("borrow.rs:2"), "{error}");
    assert!(error.contains("sibling"), "{error}");
    assert!(
        error.contains("does not support integer width `u128`"),
        "{error}"
    );
}

#[test]
#[ignore = "requires the separately built pinned Charon/compiler; run explicitly after scripts/build-charon.sh"]
fn charon_trial_live_refresh_and_compiler_rejections() {
    let p = charon_project();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CHARON_SIDECAR, &prepared).unwrap();
    for (source, expected) in [
        (
            include_str!("../design/borrow-probes/charon-borrow-rejected.rs"),
            "E0506",
        ),
        (
            include_str!("../design/borrow-probes/charon-move-rejected.rs"),
            "E0382",
        ),
    ] {
        fs::remove_file(p.artifact("trial.rs")).unwrap();
        fs::write(p.root.join("trial.rs"), source).unwrap();
        let error = p.refresh().unwrap_err();
        assert!(error.contains(expected), "{error}");
        assert!(!p.artifact("trial.rs").exists());
        fs::write(p.root.join("trial.rs"), CHARON_SOURCE).unwrap();
        p.refresh().unwrap();
    }
    fs::write(p.root.join("trial.rs"), "pub fn wide(x: u64) -> u64 { x }").unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(
        "verifying \"trial.rs\"; fn wide(x: u64) -> u64 { ensures result == x; }",
        &prepared,
    )
    .unwrap();
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.3s in the parallel gate; other gate tests reach the same code"]
fn rust_typed_import_verifies_borrow_parent_reuse_and_field_frame() {
    let p = gate_fixtures::project("basic", SOURCE);
    let prepared = p.prepared().unwrap();
    let (_, verified) =
        ProgramVerificationSession::new_program_prepared(SIDECAR, &prepared).unwrap();
    assert_eq!(verified.len(), 12);
    let false_claim = SIDECAR.replace("ensures result == 8;", "ensures result == 9;");
    assert!(ProgramVerificationSession::new_program_prepared(&false_claim, &prepared).is_err());
}
#[test]
fn rust_lock_rejects_changed_source_and_artifact() {
    let p = gate_fixtures::project("basic", SOURCE);
    fs::write(p.root.join("borrow.rs"), format!("{SOURCE}\n// changed")).unwrap();
    assert!(
        p.prepared()
            .unwrap_err()
            .contains("differs from its import lock")
    );
    fs::write(p.root.join("borrow.rs"), SOURCE).unwrap();
    fs::write(p.artifact("borrow.rs"), b"{}").unwrap();
    assert!(p.prepared().unwrap_err().contains("lock differs"));
}
fn assert_native_boundary_proof(source: &str, sidecar: &str) {
    let p = Project::new(source);
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{source}: {}", error.message()));
    let false_claim = sidecar.replacen("ensures ", "ensures 0 == 1; ensures ", 1);
    assert_ne!(false_claim, sidecar);
    assert!(ProgramVerificationSession::new_program_prepared(&false_claim, &prepared).is_err());
    // A reference parameter's type grants authority when no clause names
    // it, so a contract that grants none names an empty range.
    for (permission, none) in [
        ("owns bytes[0..1];", "views bytes[0..0];"),
        ("owns *p;", "views p[0..0];"),
        ("views bytes[0..2];", "views bytes[0..0];"),
        ("owns *bytes;", "views bytes[0..0];"),
    ] {
        if sidecar.contains(permission) {
            assert!(
                ProgramVerificationSession::new_program_prepared(
                    &sidecar.replace(permission, none),
                    &prepared
                )
                .is_err()
            );
        }
    }
}

#[test]
fn rust_items_linked_under_library_symbols_are_refused() {
    let function = |attribute: &str, name: &str| {
        format!("#[unsafe({attribute})]\npub fn {name}(x: i32) -> i32 {{ x }}")
    };
    // LLVM knows both. rustc itself refuses some others, such as `write` here.
    for (attribute, name, symbol) in [
        ("no_mangle", "remove", "remove"),
        ("export_name = \"abs\"", "own", "abs"),
    ] {
        let p = Project::new(&function(attribute, name));
        let error = p.refresh().unwrap_err();
        let expected = format!("an item linked as `{symbol}` is not supported");
        assert!(error.contains(&expected), "{attribute}: {error}");
    }
    let p = Project::new(&function("no_mangle", "checked_step"));
    p.refresh().unwrap();
    // A crate import extracts only what its roots reach.
    for (unreached, expected) in [
        (
            "#[no_mangle] pub fn abs(x: i32) -> i32 { x }",
            Some("an item linked as `abs`"),
        ),
        (
            "#[no_mangle] pub fn checked_step(x: i32) -> i32 { x }",
            None,
        ),
    ] {
        let p = Project::isolated(&format!("pub fn root(x: i32) -> i32 {{ x }}\n{unreached}"));
        fs::write(
            p.project_file(),
            r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}},
                "crate": {"name": "borrow", "edition": "2021", "features": [],
                    "roots": ["borrow::root"], "files": ["borrow.rs"]}}}}"#,
        )
        .unwrap();
        match (p.refresh(), expected) {
            (Err(error), Some(expected)) => assert!(error.contains(expected), "{error}"),
            (result, None) => {
                result.unwrap();
            }
            (Ok(_), Some(_)) => panic!("accepted: {unreached}"),
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live compiler/extraction checks measured at 10–20 s"]
fn rust_compiler_and_subset_rejections_are_distinct() {
    // u64 is supported; use u128 below to exercise the unsupported-width path.
    assert_native_boundary_proof(
        "pub fn identity(x: u64) -> u64 { x }",
        "verifying \"borrow.rs\"; fn identity(x: u64) -> u64 { ensures result == x; }",
    );
    for (source, diagnostic) in [
        (
            "pub fn bad(p: &mut i32) { let child = &mut *p; *p = 4; *child = 7; }",
            "cannot assign",
        ),
        ("pub fn bad(x: u128) -> u128 { x }", "integer width"),
        (
            "pub fn bad(mut x: i32) -> i32 { loop { x += 1; } }",
            "MIR loop requires a conditional while header",
        ),
        ("mod other; pub fn ok(x:i32)->i32{x}", "compiler exited"),
        (
            "pub fn ok(x:i32)->i32 { include!(\"other.rs\") }",
            "compiler exited",
        ),
        (
            "pub unsafe fn bad(x:i32)->i32{x}",
            "unsafe, foreign, or generic",
        ),
    ] {
        let p = Project::new(source);
        let error = p.refresh().unwrap_err();
        assert!(error.contains(diagnostic), "expected {diagnostic}: {error}");
        assert!(!p.artifact("borrow.rs").exists());
    }
}
/// Replace the proof of one top-level function in a fixture sidecar.
fn with_rust_fixture_contract(source: &str, function: &str, contract: &str) -> String {
    let head = format!("\nfn {function}(");
    let start = source.find(&head).expect("fixture function exists");
    let after_head = start + head.len();
    let end = source[after_head..]
        .find("\nfn ")
        .map_or(source.len(), |next| after_head + next);
    format!(
        "{}\n{}\n{}",
        &source[..start],
        contract.trim(),
        &source[end..]
    )
}

// The declaration head, after `fn `, of the line-starting `fn` declaration
// that encloses the unique text `text`.
fn enclosing_fn(source: &str, text: &str) -> String {
    let (line, _) = claims::position(source, text);
    let declaration = source
        .lines()
        .take(line)
        .filter_map(|line| line.trim_start().strip_prefix("fn "))
        .last()
        .unwrap_or_else(|| panic!("`{text}` is in no `fn` declaration"));
    let end = declaration.find(['(', '<']).unwrap_or(declaration.len());
    declaration[..end].to_string()
}

// Check the complete function proof, including every postcondition and path,
// without rechecking unrelated bodies already covered by the original module.
fn verify_rust_function(
    source: &str,
    prepared: &click::languages::rust::PreparedRustImport,
    name: &str,
) -> Result<(), click::surface::ClickError> {
    verify_rust_proof_after(source, prepared, &format!("fn {name}("))
}

// A unique source head also selects methods inside an impl and generic
// functions, whose spelling does not end with an opening parenthesis.
fn verify_rust_proof_after(
    source: &str,
    prepared: &click::languages::rust::PreparedRustImport,
    head: &str,
) -> Result<(), click::surface::ClickError> {
    let start = source.find(head).expect("the function exists") + head.len();
    let offset = start + source[start..].find('{').unwrap();
    let prefix = &source[..offset];
    let line = prefix.bytes().filter(|&byte| byte == b'\n').count() + 1;
    let column = prefix.rsplit('\n').next().unwrap().len() + 1;
    click::surface::verify_sources_at(
        source,
        &click::surface::ProgramInputs::program(prepared),
        line,
        column,
    )
    .map(|_| ())
}

#[cfg(not(feature = "fast-gate"))]
fn assert_cli(p: &Project, args: &[&str]) {
    let result = p.cli(args);
    assert!(
        result.status.success(),
        "{args:?}: stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 3s in the parallel gate"]
fn rust_ordinary_cli_locks_and_verifies() {
    let p = Project::new(SOURCE);
    assert_cli(&p, &["capture"]);
    assert_cli(&p, &["verify"]);
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn rust_cli_profile_and_audit_use_the_shared_engine() {
    let p = Project::new(SOURCE);
    p.refresh().unwrap();
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
}
/// Every smart site of a proof over slice values and subslices expands to
/// a proof that verifies: an `unfold` names a slice argument as one value,
/// a subslice's length is its `.len()`, and a `from_raw_parts` call stays
/// the call it is.
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn rust_slice_value_proofs_expand_to_verified_proofs() {
    let p = Project::new("pub fn first(bytes: &[u8]) -> u8 { bytes[0] }\n");
    fs::write(
        p.root.join("borrow.click"),
        "import click::rust::slice;\nverifying \"borrow.rs\";\n\
         function half(bytes: &[u8]) -> &[u8] { slice::from_raw_parts(bytes.as_ptr(), bytes.len() / 2u64) }\n\
         function size(bytes: &[u8]) -> usize { bytes.len() }\n\
         fn first(bytes: &[u8]) -> u8 {\n    requires bytes.len() == 4u64;\n    views bytes[0..4];\n    ensures result == bytes[0];\n} by {\n    \
         have half(bytes).len() == bytes.len() / 2u64;\n    \
         have half(bytes)[0] == bytes[0];\n    \
         have size(half(bytes)) == bytes.len() / 2u64;\n    \
         have bytes[1..3][0] == bytes[1];\n    \
         have bytes[2..].len() == 2u64;\n    \
         have forall (k: uint64) { k <= 4u64 implies bytes[k..].len() == bytes.len() - k };\n    \
         have bytes[0..4] == slice::from_raw_parts(bytes.as_ptr(), 4u64);\n    \
         step_until(function.exit);\n    close();\n}\n",
    )
    .unwrap();
    p.refresh().unwrap();
    assert_cli(&p, &["audit", "expansion"]);
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn rust_cli_expansion_reverifies_through_ordinary_entry() {
    let p = Project::new(SOURCE);
    p.refresh().unwrap();
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures parent.left == 8;"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn rust_checked_arithmetic_requires_a_panic_freedom_bound() {
    let p = Project::new("pub fn increment(x:i32)->i32 { x + 1 }");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let claim = "verifying \"borrow.rs\"; fn increment(x: i32) -> i32 { ensures result == x + 1; }";
    assert!(ProgramVerificationSession::new_program_prepared(claim, &prepared).is_err());
    let bounded = claim.replace("ensures result", "requires x < 2147483647; ensures result");
    ProgramVerificationSession::new_program_prepared(&bounded, &prepared).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn rust_boolean_return_and_local_initialization_verify() {
    let p = Project::new("pub fn invert(x:bool)->bool { let answer = !x; answer }");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let claim = "verifying \"borrow.rs\"; fn invert(x: bool) -> bool { ensures result == (if x == true { false } else { true }); } by { if x == false { step_until(function.exit); close(); } else { step_until(function.exit); close(); } }";
    ProgramVerificationSession::new_program_prepared(claim, &prepared).unwrap();
}

/// A `u32` read through a reference takes its 32-bit kind from the
/// reference's type, and `as i32` is the sign cast σ: `4294967295u32` read
/// so is `-1`; the plain `u32` read is the control. Rust raw-pointer
/// reinterpretation is not imported (raw pointers are later work), so the
/// conversion is the only way a Rust program reads a cell at the other
/// signedness.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn rust_a_u32_cell_read_as_i32_is_its_sign_cast() {
    let p = Project::new(
        "pub fn read_signed(value: &u32) -> i32 { *value as i32 }\n\
         pub fn read_unsigned(value: &u32) -> u32 { *value }\n\
         pub fn store_and_read_signed(value: &mut u32) -> i32 { *value = 4294967295; *value as i32 }\n",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let claim = "verifying \"borrow.rs\";\n\
        fn read_signed(value: &u32) -> i32 { views *value; requires *value == 4294967295u32; ensures result == -1; }\n\
        fn read_unsigned(value: &u32) -> u32 { views *value; requires *value == 4294967295u32; ensures result == 4294967295u32; }\n\
        fn store_and_read_signed(value: &mut u32) -> i32 { owns *value; ensures result == -1; ensures *value == 4294967295u32; }\n";
    ProgramVerificationSession::new_program_prepared(claim, &prepared).unwrap();
    let wrong = claim.replace("ensures result == -1; }", "ensures result == 1; }");
    assert_ne!(wrong, claim);
    assert!(ProgramVerificationSession::new_program_prepared(&wrong, &prepared).is_err());
}

/// `(u as i32) < 0` compares `u`'s word as `int32`. The implicit tail splits
/// on that order, spelled `(int32)u < 0`: written `u < 0`, it lowered to the
/// unsigned order, which is false, and the execution could not advance. Both
/// cases verify, and a claim of the wrong case is refused.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.3s in the parallel gate (2026-10-26); the C mdtest and the integer fixture's Rust `sign_bit_set` cover it in the gate"]
fn rust_execute_splits_a_sign_cast_order_as_a_signed_comparison() {
    let p = Project::new("pub fn sign_bit_set(u: u32) -> bool { (u as i32) < 0 }\n");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let claim = "verifying \"borrow.rs\";\n\
        fn sign_bit_set(u: u32) -> bool {\n\
            ensures result implies u > 2147483647u32;\n\
            ensures u > 2147483647u32 implies result;\n\
        }\n";
    ProgramVerificationSession::new_program_prepared(claim, &prepared).unwrap();
    let wrong = claim.replace("implies result;", "implies not result;");
    assert_ne!(wrong, claim);
    assert!(ProgramVerificationSession::new_program_prepared(&wrong, &prepared).is_err());
}

/// A Rust `u32` literal above `i32::MAX` is a `uint32` constant: stated,
/// stored through `&mut u32`, read back and returned as that number, and a
/// refusal prints it in its own type, not as the negative `int32` reading.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.9s in the parallel gate"]
fn rust_a_u32_constant_above_i32_max_is_stated_stored_and_read_as_itself() {
    let p = Project::new(
        "pub fn literal() -> u32 { 4000000000 }\n\
         pub fn stored(value: &mut u32) -> u32 { *value = 4000000000; *value }\n\
         pub fn stated(value: &u32) -> u32 { *value }\n",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let claim = "verifying \"borrow.rs\";\n\
        fn literal() -> u32 { ensures result == 4000000000u32; }\n\
        fn stored(value: &mut u32) -> u32 { owns *value; ensures result == 4000000000u32; ensures *value == 4000000000u32; }\n\
        fn stated(value: &u32) -> u32 { views *value; requires *value == 4000000000u32; ensures result == 4000000000u32; }\n";
    ProgramVerificationSession::new_program_prepared(claim, &prepared).unwrap();
    let wrong = claim.replace(
        "owns *value; ensures result == 4000000000u32;",
        "owns *value; ensures result == 1u32;",
    );
    assert_ne!(wrong, claim);
    let Err(error) = ProgramVerificationSession::new_program_prepared(&wrong, &prepared) else {
        panic!("the stored value is not 1");
    };
    let message = error.message();
    assert!(message.contains("4000000000"), "{message}");
    assert!(!message.contains("-294967296"), "{message}");
}

/// A Rust `u32` equality is filed at `uint32` and is the same fact as the
/// `int32` equality of its word (rule K6): `*value == 4294967295u32` is
/// stated, used to prove the `u32` result and its `i32` reading, and a
/// refusal prints it in its own type, not as `== -1`.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.2s in the parallel gate"]
fn rust_a_u32_equality_above_i32_max_is_stated_used_and_printed_as_itself() {
    let p = Project::new(
        "pub fn read(value: &u32) -> u32 { *value }\n\
         pub fn view(value: &u32) -> i32 { *value as i32 }\n",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let claim = "verifying \"borrow.rs\";\n\
        fn read(value: &u32) -> u32 { views *value; requires *value == 4294967295u32; ensures result == 4294967295u32; }\n\
        fn view(value: &u32) -> i32 { views *value; requires *value == 4294967295u32; ensures result == -1; }\n";
    ProgramVerificationSession::new_program_prepared(claim, &prepared).unwrap();
    let wrong = claim.replace(
        "views *value; requires *value == 4294967295u32; ensures result == 4294967295u32; }",
        "requires *value == 4294967295u32; ensures result == 1u32; }",
    );
    assert_ne!(wrong, claim);
    let Err(error) = ProgramVerificationSession::new_program_prepared(&wrong, &prepared) else {
        panic!("the claim is wrong and the read is not viewed");
    };
    let message = error.message();
    assert!(message.contains("== 4294967295u32"), "{message}");
    assert!(!message.contains("== -1"), "{message}");
}

const MOVE_SOURCE: &str = include_str!("../examples/rust-move-drop/guard.rs");
const MOVE_SIDECAR: &str = include_str!("../examples/rust-move-drop/guard.click");
fn moves_project(source: &str) -> (Project, String) {
    let p = Project::new(source);
    let sidecar = MOVE_SIDECAR.replace("guard.rs", "borrow.rs");
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    (p, sidecar)
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 5s in the parallel gate"]
fn rust_moves_drop_effect_and_return_capture_verify() {
    let (p, sidecar) = moves_project(MOVE_SOURCE);
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    let output = p.cli(&["verify", "--trace-proof", "restore"]);
    let trace = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(trace.contains("proof trace"), "{trace}");
    assert!(!trace.contains("__rust_mir_"), "{trace}");
    for wrong in [
        sidecar.replace("ensures *value == old(*value);", "ensures *value == 7;"),
        sidecar.replace(
            "ensures *self.slot == old(self.saved);",
            "ensures *self.slot == 7;",
        ),
        sidecar.replace(
            "ensures result == (if early { 7 } else { 9 });",
            "ensures result == old(*value);",
        ),
        sidecar[sidecar.find("fn restore").unwrap()..]
            .to_string()
            .replace("fn restore", "verifying \"borrow.rs\"; fn restore"),
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(&wrong, &prepared).is_err());
    }
    assert_eq!(
        fs::read_to_string(p.root.join("borrow.rs")).unwrap(),
        MOVE_SOURCE
    );
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live compiler/extraction checks measured at 10–20 s"]
fn rust_move_borrow_conflicts_and_partial_moves_fail_closed() {
    assert_native_boundary_proof(
        "pub struct S<'a> {pub p:&'a mut i32} pub fn bad(p:&mut i32) {let a=S{p};let moved=a.p;*moved=4;}",
        "verifying \"borrow.rs\"; fn bad(p: &mut i32) { owns *p; ensures *p == 4; }",
    );

    for (source, diagnostic) in [
        (
            "pub struct S {pub x:i32} pub fn bad()->i32 {let a=S{x:1};let b=a; a.x}",
            "use of moved value",
        ),
        (
            "pub struct S {pub x:i32} pub fn bad()->i32 {let a=S{x:1};let r=&a;let b=a;r.x}",
            "cannot move out",
        ),
        (
            "pub struct S {pub x:i32} pub fn bad(a:S)->i32 {a.x}",
            "Rust value type",
        ),
    ] {
        let p = Project::new(source);
        let error = p.refresh().unwrap_err();
        assert!(error.contains(diagnostic), "{error}");
    }
}
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn rust_move_drop_cli_proofs_expand_and_reverify() {
    let (p, _) = moves_project(MOVE_SOURCE);
    p.refresh().unwrap();
    assert_cli(
        &p,
        &[
            "audit",
            "expansion",
            "--claim",
            &p.claim("ensures *value == old(*value);\n} ‸by {"),
        ],
    );
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures *value == old(*value);\n} ‸by {"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_conditional_move_and_explicit_drop_verify() {
    let source = format!(
        "{}    if early {{ let moved = guard; *moved.slot = 7; std::mem::drop(moved); 7 }}\n    else {{ *guard.slot = 9; 9 }}\n}}\n",
        MOVE_SOURCE.split("    let moved = guard;").next().unwrap()
    );
    let (p, sidecar) = moves_project(&source);
    // This implementation has different cleanup points from the example.
    let (contract, _) = sidecar.split_once("\n} by {\n").unwrap();
    let sidecar = format!("{contract}\n}}\n");
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_owned_field_borrow_recovery_verifies() {
    // Preserve the ordinary Rust source that exposed fragmented ownership at
    // the outer destructor call. Do not alter it to make the proof pass.
    let source = format!(
        "{}pub fn cleanup(value:&mut i32) {{ let mut first = Guard {{slot:value,saved:1}}; let second = Guard {{slot:&mut first.saved,saved:42}}; }}",
        MOVE_SOURCE.split("pub fn restore").next().unwrap()
    );
    let (p, _) = moves_project(&source);
    let sidecar = format!(
        "{}fn cleanup(value: &mut i32) {{ owns *value; ensures *value == 42; }}",
        MOVE_SIDECAR.split("fn restore").next().unwrap()
    )
    .replace("guard.rs", "borrow.rs");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("*value == 42", "*value == 1"),
            &prepared
        )
        .is_err()
    );
    assert_eq!(
        fs::read_to_string(p.root.join("borrow.rs")).unwrap(),
        source
    );
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn rust_owned_field_borrow_cli_expands_and_reverifies() {
    let p = Project::new(include_str!("../examples/rust-field-borrow/guard.rs"));
    fs::write(
        p.root.join("borrow.click"),
        include_str!("../examples/rust-field-borrow/guard.click").replace("guard.rs", "borrow.rs"),
    )
    .unwrap();
    p.refresh().unwrap();
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures *value == 42;"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_owned_field_parent_can_write_after_explicit_child_drop() {
    let source = format!(
        "{}pub fn cleanup(value:&mut i32) {{ let mut first = Guard {{slot:value,saved:1}}; let second = Guard {{slot:&mut first.saved,saved:42}}; std::mem::drop(second); first.saved = 43; }}",
        MOVE_SOURCE.split("pub fn restore").next().unwrap()
    );
    let (p, _) = moves_project(&source);
    let sidecar = format!(
        "{}fn cleanup(value: &mut i32) {{ owns *value; ensures *value == 43; }}",
        MOVE_SIDECAR.split("fn restore").next().unwrap()
    )
    .replace("guard.rs", "borrow.rs");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: live exclusive reborrow and parent reuse with checked expansion"]
fn rust_exclusive_reborrow_updates_value_before_parent_reuse_without_child_drop() {
    // The helper is the unchanged body of the resource-correspondence witness.
    // Its parent is reused after the child's last use, before child storage ends.
    let witness = include_str!("../design/borrow-probes/resource_correspondence.rs");
    let start = witness.find("fn set_seven(").unwrap();
    let end = start + witness[start..].find("\n}").unwrap() + "\n}".len();
    let helper = &witness[start..end];
    let source = format!(
        "{helper}\npub fn update(value: &mut i32) {{ set_seven(value); }}\npub fn nested(value: &mut i32, neighbor: &mut i32) {{ update(value); *neighbor = 9; }}"
    );
    let p = Project::new(&source);
    let proof = "verifying \"borrow.rs\";\nfn set_seven(value: &mut i32) { owns *value; ensures *value == 8; }\nfn update(value: &mut i32) { owns *value; ensures *value == 8; }\nfn nested(value: &mut i32, neighbor: &mut i32) { owns *value; owns *neighbor; ensures *value == 8; ensures *neighbor == 9; }\n";
    fs::write(p.root.join("borrow.click"), proof).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    // Source borrow ending evidence is independent of the existing call receipts.
    // Locate the actual imported child borrow and its last store, not StorageDead.
    let helper = prepared
        .export()
        .functions
        .iter()
        .find(|f| f.name.rsplit("::").next() == Some("set_seven"))
        .unwrap();
    let mir = helper.mir.as_ref().unwrap();
    let (block, borrow, child) = mir
        .blocks
        .iter()
        .enumerate()
        .find_map(|(block, body)| {
            body.statements
                .iter()
                .enumerate()
                .find_map(|(index, statement)| match statement {
                    click::languages::rust::schema::MirStatement::Assign {
                        target: click::languages::rust::schema::Expression::Local { name },
                        value: click::languages::rust::schema::Expression::Borrow { .. },
                    } => Some((block, index, name)),
                    _ => None,
                })
        })
        .unwrap();
    let last_store = mir.blocks[block].statements.iter().enumerate().find_map(|(index, statement)| {
        match statement {
            click::languages::rust::schema::MirStatement::Assign {
                target: click::languages::rust::schema::Expression::Deref { reference, .. }, ..
            } if matches!(reference.as_ref(), click::languages::rust::schema::Expression::Local { name } if name == child) => Some(index),
            _ => None,
        }
    }).unwrap();
    use click::languages::rust::borrow_frontiers::{FrontierRefusal, MirPoint};
    let borrow_point = MirPoint {
        block,
        statement: borrow,
    };
    let end_point = MirPoint {
        block,
        statement: last_store + 1,
    };
    let ending = prepared
        .certify_scalar_reference_end(&helper.name, borrow_point, end_point)
        .unwrap();
    assert!(std::ptr::eq(ending.function(), helper));
    assert_eq!(ending.import_identity(), prepared.identity());
    let accesses = ending.memory_accesses_at(MirPoint {
        block,
        statement: last_store,
    });
    assert_eq!(accesses.len(), 1);
    assert_eq!(
        accesses[0].kind(),
        click::languages::rust::borrow_frontiers::ScalarReferenceAccessKind::Write
    );
    assert_eq!(Some(accesses[0].reference_local()), child.source_name());
    assert_eq!(accesses[0].borrow_point(), borrow_point);
    assert_eq!(accesses[0].import_identity(), prepared.identity());
    let click::languages::rust::schema::MirStatement::Assign { target, .. } =
        &mir.blocks[block].statements[last_store]
    else {
        panic!()
    };
    assert!(std::ptr::eq(accesses[0].place(), target));
    assert!(ending.memory_accesses_at(end_point).is_empty());
    assert_eq!(
        prepared
            .certify_scalar_reference_end(
                &helper.name,
                borrow_point,
                MirPoint {
                    block,
                    statement: borrow + 1
                }
            )
            .unwrap_err(),
        FrontierRefusal::FutureUse
    );
    ProgramVerificationSession::new_program_prepared(proof, &prepared).unwrap();
    for invalid in [
        proof.replacen("ensures *value == 8;", "ensures *value == 7;", 1),
        proof.replacen("owns *value;", "views *value;", 1),
        proof.replacen(
            "fn update(value: &mut i32) { owns *value;",
            "fn update(value: &mut i32) { views *value;",
            1,
        ),
        proof.replace("owns *neighbor;", "views *neighbor;"),
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("fn set_seven(value: &mut i32) { owns *value; ‸ensures *value == 8; }"),
            "--in-place",
        ],
    );
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("fn update(value: &mut i32) { owns *value; ‸ensures *value == 8; }"),
            "--in-place",
        ],
    );
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures *value == 8; ensures *neighbor == 9; }"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
    assert_eq!(
        fs::read_to_string(p.root.join("borrow.rs")).unwrap(),
        source
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn rust_owned_disjoint_mutable_fields_verify() {
    let source = "pub struct Pair {pub x:i32,pub y:i32} pub fn set(left:&mut i32,right:&mut i32) {*left=7;*right=9;} pub fn fields()->i32 {let mut pair=Pair{x:1,y:2}; let left=&mut pair.x; let right=&mut pair.y; set(left,right); if pair.y == 9 {pair.x} else {0}}";
    let p = Project::new(source);
    let sidecar = "verifying \"borrow.rs\"; fn set(left: &mut i32, right: &mut i32) {owns *left;owns *right;ensures *left==7;ensures *right==9; } fn fields() -> i32 {ensures result==7; }";
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("result==7", "result==0"),
            &prepared
        )
        .is_err()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live compiler/extraction checks measured at 10–20 s"]
fn rust_owned_field_conflicting_parent_access_is_rejected_by_compiler() {
    let prefix = MOVE_SOURCE.split("pub fn restore").next().unwrap();
    for (suffix, diagnostic) in [
        ("first.saved=5; std::mem::drop(second);", "cannot assign"),
        (
            "std::mem::drop(first); std::mem::drop(second);",
            "cannot move out",
        ),
        (
            "std::mem::drop(second); *second.slot=5;",
            "use of moved value",
        ),
    ] {
        let source = format!(
            "{prefix}pub fn bad(value:&mut i32) {{ let mut first=Guard{{slot:value,saved:1}}; let second=Guard{{slot:&mut first.saved,saved:42}}; {suffix} }}"
        );
        let p = Project::new(&source);
        let error = p.refresh().unwrap_err();
        assert!(error.contains(diagnostic), "{error}");
        assert_eq!(
            fs::read_to_string(p.root.join("borrow.rs")).unwrap(),
            source
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn rust_moves_plain_struct_and_reads_destination() {
    let p =
        Project::new("pub struct S {pub x:i32} pub fn plain()->i32 {let a=S{x:17}; let b=a; b.x}");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(
        "verifying \"borrow.rs\"; fn plain() -> i32 {ensures result == 17; }",
        &prepared,
    )
    .unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_two_guards_clean_up_in_reverse_construction_order() {
    use click::languages::rust::schema::{MirStatement as S, MirTerminator as T};
    let source = format!(
        "{}pub fn cleanup(left:&mut i32,right:&mut i32) {{ let first=Guard{{slot:left,saved:17}}; let second=Guard{{slot:right,saved:42}}; }}",
        MOVE_SOURCE.split("pub fn restore").next().unwrap()
    );
    let (p, _) = moves_project(&source);
    let sidecar = format!("{}fn cleanup(left: &mut i32, right: &mut i32) {{ owns *left; owns *right; ensures *left == 17; ensures *right == 42; }}", MOVE_SIDECAR.split("fn restore").next().unwrap()).replace("guard.rs", "borrow.rs");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    let mir = prepared
        .export()
        .functions
        .iter()
        .find(|f| f.name == "cleanup")
        .unwrap()
        .mir
        .as_ref()
        .unwrap();
    let constructors = mir
        .blocks
        .iter()
        .flat_map(|b| &b.statements)
        .filter_map(|s| match s {
            S::Initialize { target, .. } => Some(target.clone()),
            _ => None,
        })
        .collect::<Vec<_>>();
    let mut drops = Vec::new();
    let mut block = 0;
    loop {
        match &mir.blocks[block].terminator {
            T::Drop { local, target, .. } => {
                drops.push(local.clone());
                block = *target;
            }
            T::Goto { target } => block = *target,
            T::Return => break,
            _ => panic!("unexpected cleanup edge"),
        }
    }
    assert_eq!(drops, constructors.into_iter().rev().collect::<Vec<_>>());
}

const ENUMS_SIDECAR: &str = include_str!("../examples/rust-enums/shapes.click");
fn rust_enums_project() -> Project {
    let p = Project::from_fixture("examples/rust-enums");
    fs::write(p.root.join("borrow.click"), ENUMS_SIDECAR).unwrap();
    p
}

/// A Rust enum is the `spec enum` the import declares: false claims about
/// construction, a matched field, and a variant test are refused, and
/// `step()` refuses at a `match` whose variant is open, naming the proof
/// `match` that splits it.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.7s in the parallel gate"]
fn rust_enum_claims_are_checked_and_step_names_the_match_split() {
    let p = rust_enums_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(
        include_str!("fixtures/rust-verification/enums.click"),
        &prepared,
    )
    .unwrap_or_else(|error| panic!("{error:?}"));
    for (owner, invalid) in [
        (
            "square",
            ENUMS_SIDECAR.replace(
                "ensures result == Shape::Rect(side, side);",
                "ensures result == Shape::Rect(side, 0u32);",
            ),
        ),
        (
            "perimeter",
            ENUMS_SIDECAR.replace("Shape::Circle(r) => r * 6u32,", "Shape::Circle(r) => r * 4u32,"),
        ),
        (
            "grow",
            ENUMS_SIDECAR.replace(
                "Shape::Circle(r) => Shape::Circle(r + 1u32),",
                "Shape::Circle(r) => Shape::Circle(r),",
            ),
        ),
        (
            "radius",
            ENUMS_SIDECAR.replace(
                "Shape::Circle(r) => r, Shape::Rect(w, h) => 0u32, Shape::Empty => 0u32 };",
                "Shape::Circle(r) => r, Shape::Rect(w, h) => w, Shape::Empty => 0u32 };",
            ),
        ),
        (
            "is_empty",
            ENUMS_SIDECAR.replace(
                "ensures result == (s == Shape::Empty);",
                "ensures result == (s == Shape::Circle(0u32));",
            ),
        ),
        // Without the requirement the `+ 1` can overflow and panic.
        (
            "grow",
            ENUMS_SIDECAR.replace(
                "requires match s { Shape::Circle(r) => r, Shape::Rect(w, h) => 0u32, Shape::Empty => 0u32 } < 4294967295u32;",
                "",
            ),
        ),
    ] {
        assert_ne!(invalid, ENUMS_SIDECAR);
        assert!(
            verify_rust_function(&invalid, &prepared, owner).is_err(),
            "{owner} accepted a false claim"
        );
    }
    let stepped = "verifying \"shapes.rs\";\nfn is_empty(s: Shape) -> bool { ensures result == (s == Shape::Empty); } by { step(); step(); step(); step(); step(); step(); step(); close(); }\n";
    let error = ProgramVerificationSession::new_program_prepared(stepped, &prepared)
        .err()
        .expect("step() does not pass an open match");
    assert!(
        error.to_string().contains(
            "reached a Rust `match` of `s`, whose variant is not known here; each variant is its own proof arm. Write `match s { Shape::Circle(s_circle_0) => { ... }, Shape::Rect(s_rect_0, s_rect_1) => { ... }, Shape::Empty => { ... } }` here"
        ),
        "{error}"
    );
}

const SIGNED_MATCH_SIDECAR: &str =
    include_str!("fixtures/rust-verification/enum-signed-match/e.click");

fn signed_match_project() -> Project {
    let p = Project::from_fixture("tests/fixtures/rust-verification/enum-signed-match");
    fs::write(p.root.join("borrow.click"), SIGNED_MATCH_SIDECAR).unwrap();
    p
}

#[cfg(not(feature = "fast-gate"))]
fn signed_match_explicit_proof() -> String {
    format!(
        "{} by {{ match amount {{ Amount::Credit(x) => {{ step_until(function.exit); close(); }}, Amount::Debit(x) => {{ step_until(function.exit); have result == -1i32 * x by {{ close(); }} have match amount {{ Amount::Credit(y) => y as i32, Amount::Debit(y) => 0i32 - y }} == 0i32 - x by {{ rewrite(amount, Amount::Debit(x)); close(); }} close(); }} }} }}",
        SIGNED_MATCH_SIDECAR.trim()
    )
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.3s in the parallel gate"]
fn rust_enum_signed_match_arithmetic_verifies() {
    let p = signed_match_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SIGNED_MATCH_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error}"));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.7s in the parallel gate"]
fn rust_enum_signed_match_wrong_arm_reports_unsuccessful_search() {
    let p = signed_match_project();
    let prepared = p.prepared().unwrap();
    let invalid = SIGNED_MATCH_SIDECAR.replace("0i32 - x", "1i32 - x");
    let report = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
        .err()
        .expect("the wrong arm must fail")
        .concise_report();
    assert!(report.starts_with("unsuccessful search:"), "{report}");
    assert!(!report.contains("could not lower"), "{report}");
    assert!(report.contains("goal:"), "{report}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.1s in the parallel gate"]
fn rust_enum_signed_match_explicit_split_verifies() {
    let p = signed_match_project();
    let prepared = p.prepared().unwrap();
    let explicit = signed_match_explicit_proof();
    ProgramVerificationSession::new_program_prepared(&explicit, &prepared)
        .unwrap_or_else(|error| panic!("{error}"));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: checked proof expansion"]
fn rust_enum_signed_match_expansion_checks_without_search() {
    let p = signed_match_project();
    let prepared = p.prepared().unwrap();
    let source = signed_match_explicit_proof();
    let claim = claims::claim_prepared(&source, &prepared, "} ‸by { match amount {");
    let expanded =
        click::surface::expand_program_prepared_claim_source_by_label(&source, &prepared, &claim)
            .unwrap_or_else(|error| panic!("{error}"));
    click::surface::without_implicit_solve_for_claim(&claim, || {
        ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
            .map(|_| ())
            .map_err(|error| error.to_string())
    })
    .unwrap_or_else(|error| panic!("{error}\n{expanded}"));
}

#[cfg(not(feature = "fast-gate"))]
/// The implicit tail's proof `match`, expanded, verifies as written: its arms
/// cite the requirement each arm instantiates at its constructor.
#[test]
#[ignore = "nightly: checked proof expansion"]
fn rust_enum_match_expansions_verify() {
    let p = rust_enums_project();
    for claim in [
        "ensures result == grown_shape(s) by {",
        "ensures result == (s == Shape::Empty);",
        "ensures x == 0u32 implies result == 10u32;",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    let expanded = fs::read_to_string(p.root.join("borrow.click")).unwrap();
    assert!(
        expanded.contains("Shape::Circle(s_circle_0) => {"),
        "{expanded}"
    );
    assert_cli(&p, &["verify"]);
}

#[cfg(not(feature = "fast-gate"))]
const UNSIGNED_SOURCE: &str = include_str!("../examples/rust-unsigned/arithmetic.rs");
#[cfg(not(feature = "fast-gate"))]
const UNSIGNED_SIDECAR: &str = include_str!("../examples/rust-unsigned/arithmetic.click");

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 6s in the parallel gate"]
fn rust_unsigned_arithmetic_and_expansion_verify() {
    let p = Project::new(UNSIGNED_SOURCE);
    let sidecar = UNSIGNED_SIDECAR.replace("arithmetic.rs", "borrow.rs");
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let (_, verified) =
        ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    assert_eq!(verified.len(), 8);
    let admits_overflow = sidecar.replace("4294967040u32", "4294967041u32");
    assert_ne!(admits_overflow, sidecar);
    let refusal = ProgramVerificationSession::new_program_prepared(&admits_overflow, &prepared)
        .err()
        .expect("one extra word value permits an overflowing byte sum");
    assert!(refusal.to_string().contains("add_byte"), "{refusal}");
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("ensures result == 0;", "ensures result == 1;"),
            &prepared
        )
        .is_err()
    );
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    for claim in [
        "ensures result == sum + byte as u32;",
        "ensures (result as u32) == ((value as u32 << count) & 255u32);",
        "ensures (result as u32) == (value & 255u32);",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
        assert_cli(&p, &["verify"]);
    }
}

/// A method's contract sits in an `impl` block and its receiver is `self`.
/// The language reference's Rust contract declarations: a `contract fn`, a
/// crate function meeting it by a refinement theorem that names the function
/// as a value, and a callback under it.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.1s in the parallel gate"]
fn rust_sidecar_contract_declarations_verify() {
    let p = Project::from_fixture("design/charon-trial/function-pointers");
    let sidecar = include_str!("fixtures/rust-verification/contract_declarations.click");
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
}

const BOX_SIDECAR: &str = include_str!("../design/charon-trial/boxes/boxed.click");

/// A `Box` of a crate struct made, read, written and dropped in one body:
/// `Box::new` moves the struct into an allocation that never fails, reads
/// and writes go through the box, and its drop frees the allocation. A box,
/// or an option of one, also moves out of a function and into another with
/// its allocation, which the function it moves into frees.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4.0s in the parallel gate"]
fn charon_boxes_allocate_read_write_and_free_their_struct() {
    let p = Project::from_fixture("design/charon-trial/boxes");
    fs::write(p.root.join("borrow.click"), BOX_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    // Expanding `boxed` leaves `maybe`'s named call-result field intact
    // even when the original and replay parse use different spellings.
    verify_and_replay_rust_contract(BOX_SIDECAR, &prepared, "ensures result == x + 1;\n} ‸by {");
    // A box parameter's and a box result's type grant what these clauses
    // state, so the contracts verify without them.
    let derived = BOX_SIDECAR
        .replacen(
            "    consumes allocation(b, sizeof(boxed::Cell));\n    consumes *b;\n",
            "",
            1,
        )
        .replacen(
            "    produces allocation(result, sizeof(boxed::Cell));\n    produces *result;\n",
            "",
            1,
        );
    assert_ne!(derived, BOX_SIDECAR);
    for function in ["boxed::make", "boxed::read", "boxed::through"] {
        verify_rust_function(&derived, &prepared, function)
            .unwrap_or_else(|error| panic!("{function}: {error:?}"));
    }
    for (function, before, after, expected) in [
        (
            "boxed::boxed",
            "    ensures result == x + 1;",
            "    ensures result == x;",
            "fn boxed::boxed(x: u32) -> u32 {\n    requires x < 100;\n    ‸ensures result == x;",
        ),
        (
            "boxed::boxed",
            "    requires x < 100;\n",
            "",
            "message: Rust add panic check",
        ),
        // `read` frees the box it is passed, so it cannot hand it back.
        (
            "boxed::read",
            "    consumes allocation(b, sizeof(boxed::Cell));\n    consumes *b;",
            "    owns allocation(b, sizeof(boxed::Cell));\n    owns *b;",
            "owns allocation(b, sizeof(boxed::Cell));",
        ),
        // A box's drop runs `Latch`'s own `Drop::drop` on the latch in it,
        // so `latched` must meet what that drop requires.
        (
            "boxed::latched",
            "        owns *self;\n        ensures self.count == 0;",
            "        requires self.count == 7;\n        owns *self;\n        ensures self.count == 0;",
            "message: unproved obligation: `b.count == 7`",
        ),
        // `make` returns the allocation it made.
        (
            "boxed::make",
            "    produces allocation(result, sizeof(boxed::Cell));\n",
            "",
            "message: live allocation obligation was neither returned nor freed",
        ),
        (
            "boxed::value_or",
            "    consumes cell: cell_box(o);",
            "    owns cell: cell_box(o);",
            "owns cell: cell_box(o);",
        ),
        (
            "boxed::maybe_through",
            "    ensures make == false implies result == 0;",
            "    ensures make == false implies result == x;",
            "ensures make == false implies result == x;",
        ),
    ] {
        assert!(BOX_SIDECAR.contains(before), "{before}");
        let invalid = BOX_SIDECAR.replacen(before, after, 1);
        // Recheck the complete mutated function and its dependencies, while
        // the initial successful run covers every body in the fixture.
        let error = verify_rust_function(&invalid, &prepared, function)
            .expect_err("a claim the box program does not meet must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = match expected.strip_prefix("message: ") {
            Some(text) => text.to_string(),
            None => claims::named_in_failure(&invalid, &prepared, expected),
        };
        assert!(rendered.contains(&expected), "{rendered}");
    }
}

/// A generic resource over an abstract type, `owned_box<T>(p: *mut T)`,
/// owns a value of any type in its own allocation, `allocation(p,
/// sizeof(T))` and `*p`, and is written out at a crate struct,
/// `owned_box<boxed::Cell>`, at that struct's layout. `make` produces it and
/// `read` consumes it to free the box. `sizeof(T)` is the type's own size,
/// no number Click knows: at `boxed::Cell` it is 4, so a resource that says
/// it is 8 cannot be folded there.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.7s in the parallel gate"]
fn charon_generic_resource_owns_a_value_of_any_type_in_its_allocation() {
    let p = Project::from_fixture("design/charon-trial/boxes");
    fs::write(p.root.join("borrow.click"), BOX_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    let before = "fn boxed::make(x: u32) -> Box<boxed::Cell> {
    produces allocation(result, sizeof(boxed::Cell));
    produces *result;
    ensures aligned(result, 4);
    ensures result.value == x;
}

fn boxed::read(b: Box<boxed::Cell>) -> u32 {
    consumes allocation(b, sizeof(boxed::Cell));
    consumes *b;
    ensures result == old(b.value);
}";
    let after = "resource owned_box<T>(p: *mut T) {
    field live: bool;
    fact live;
    owns allocation(p, sizeof(T));
    owns *p;
    fact p != 0;
}

fn boxed::make(x: u32) -> Box<boxed::Cell> {
    produces b: owned_box<boxed::Cell>(result);
    ensures aligned(result, 4);
    ensures result.value == x;
} by {
    step_until(function.exit);
    let b = fold(owned_box<boxed::Cell>(result), { live: true });
}

fn boxed::read(b: Box<boxed::Cell>) -> u32 {
    consumes c: owned_box<boxed::Cell>(b);
    ensures result == old(b.value);
} by {
    let {} = unfold(c);
    step_until(function.exit);
}";
    assert!(BOX_SIDECAR.contains(before));
    let sidecar = BOX_SIDECAR.replacen(before, after, 1);
    for function in ["boxed::make", "boxed::read", "boxed::through"] {
        verify_rust_function(&sidecar, &prepared, function)
            .unwrap_or_else(|error| panic!("{function}: {error:?}"));
    }
    for (function, before, after, expected) in [
        (
            "boxed::read",
            "    ensures result == old(b.value);\n} by",
            "    ensures result == old(b.value) + 1u32;\n} by",
            "ensures result == old(b.value) + 1u32;",
        ),
        // Without the resource, `read` cannot free the box.
        (
            "boxed::read",
            "    consumes c: owned_box<boxed::Cell>(b);\n",
            "    views b.value;\n",
            "message: allocation",
        ),
        // `sizeof(T)` is no fixed number: `boxed::Cell`'s is 4.
        (
            "boxed::make",
            "    fact p != 0;\n}",
            "    fact p != 0;\n    fact sizeof(T) == 8u64;\n}",
            "message: boxed::make",
        ),
    ] {
        assert!(sidecar.contains(before), "{before}");
        let invalid = sidecar.replacen(before, after, 1).replacen(
            "    let {} = unfold(c);\n",
            "",
            usize::from(after.contains("views")),
        );
        let error = verify_rust_function(&invalid, &prepared, function)
            .expect_err("a claim the box program does not meet must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = match expected.strip_prefix("message: ") {
            Some(text) => text.to_string(),
            None => claims::named_in_failure(&invalid, &prepared, expected),
        };
        assert!(rendered.contains(&expected), "{rendered}");
    }
}

/// The read computes the returned value before freeing the box. Its
/// region keeps that value available on both sides of the cleanup.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.3s in the parallel gate"]
fn charon_return_expression_result_survives_cleanup() {
    let p = Project::from_fixture("design/charon-trial/boxes");
    fs::write(p.root.join("borrow.click"), BOX_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    let contract = "    ensures result == old(b.value);\n}\n\nfn boxed::through";
    assert!(BOX_SIDECAR.contains(contract));
    let proof = |body: &str| {
        BOX_SIDECAR.replacen(
            contract,
            &format!(
                "    ensures result == old(b.value);\n}} by {{\n{body}\n}}\n\nfn boxed::through"
            ),
            1,
        )
    };
    let before_return = "    step_until(statement(0).read(0).entry);\n    step();";
    let return_expression = "statement(0).read(0).result";
    let good = proof(&format!(
        "{before_return}\n    have {return_expression} == old(b.value);\n    step_until(function.exit);\n    have result == {return_expression};"
    ));
    verify_rust_function(&good, &prepared, "boxed::read")
        .unwrap_or_else(|error| panic!("{error:?}"));
    for bad in [
        good.replace(
            "== old(b.value);\n    step_until",
            "== old(b.value) + 1u32;\n    step_until",
        ),
        good.replace("have statement(0).read(0).result", "have result"),
        good.replace(
            "have statement(0).read(0).result",
            "have at(statement(0).read(0).entry, statement(0).read(0).result)",
        ),
        good.replace("statement(0).read(0).entry", "assignment(result, 0).entry"),
    ] {
        assert!(
            verify_rust_function(&bad, &prepared, "boxed::read").is_err(),
            "{bad}"
        );
    }
}

const OPTION_BOX_SIDECAR: &str = include_str!("../design/charon-trial/option-boxes/options.click");

// An `Option<Box<R>>` owns the active variant's payload. A `match` reads
// it and dropping a `Some` frees its box. A call's
// returned one is matched, or tested by `?`, as the call step's result.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.9s in the parallel gate"]
fn charon_option_boxes_match_and_drop_their_box() {
    let p = Project::from_fixture("design/charon-trial/option-boxes");
    fs::write(p.root.join("borrow.click"), OPTION_BOX_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(OPTION_BOX_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        (
            "    ensures make implies result == x;",
            "    ensures make implies result == x + 1;",
            "ensures make implies result == x + 1;",
        ),
        (
            "    ensures make == false implies result == 0;",
            "    ensures make == false implies result == x;",
            "ensures make == false implies result == x;",
        ),
        (
            "// The call's result is tested and moved out whole: no local holds it.\n\
             fn option_boxes::read_made(x: u32, make: bool) -> u32 {\n    \
             ensures make implies result == x;",
            "// The call's result is tested and moved out whole: no local holds it.\n\
             fn option_boxes::read_made(x: u32, make: bool) -> u32 {\n    \
             ensures make implies result == x + 1;",
            "ensures make implies result == x + 1;",
        ),
        (
            "    ensures make == false implies result == Option<u32>::None;",
            "    ensures make == false implies result == Option<u32>::Some(x);",
            "ensures make == false implies result == Option<u32>::Some(x);",
        ),
    ] {
        assert!(OPTION_BOX_SIDECAR.contains(before), "{before}");
        let invalid = OPTION_BOX_SIDECAR.replacen(before, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim the option program does not meet must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = claims::named_in_failure(&invalid, &prepared, expected);
        assert!(rendered.contains(&expected), "{rendered}");
    }
}

const OPTION_VALUE_SIDECAR: &str =
    include_str!("../design/charon-trial/option-values/options.click");

// A Rust `Option<u32>` is Click's `Option<u32>` in a contract: a function
// returning one, a function matching one, and a caller composing the two
// through their contracts. So are an `Option<bool>` and, in generic code, an
// `Option<T>`, whose functions a caller at `i32` uses at `Option<i32>`. `o?`
// returns `None` or reads `Some`'s payload, in generic code too, and a
// `match` on a call's result splits the option it returned. Two `?`s in one
// function each return `None` through the same tail.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 6.9s in the parallel gate"]
fn charon_option_values_read_as_click_options() {
    let p = Project::from_fixture("design/charon-trial/option-values");
    fs::write(p.root.join("borrow.click"), OPTION_VALUE_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(OPTION_VALUE_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        (
            "    ensures make implies result == Option<u32>::Some(x);",
            "    ensures make implies result == Option<u32>::None;",
            "ensures make implies result == Option<u32>::None;",
        ),
        (
            "Option::None => 0u32 }",
            "Option::None => 1u32 }",
            "ensures result == (match o { Option::Some(v) => v, Option::None => 1u32 });",
        ),
        (
            "    ensures result == x;\n}\n\nfn option_values::flag",
            "    ensures result == 0u32;\n}\n\nfn option_values::flag",
            "ensures result == 0u32;",
        ),
        (
            "Option::Some(b) => b, Option::None => false",
            "Option::Some(b) => true, Option::None => false",
            "ensures result == (match o { Option::Some(b) => true, Option::None => false });",
        ),
        (
            "fn option_values::flagged(x: bool) -> bool {\n    ensures result == x;",
            "fn option_values::flagged(x: bool) -> bool {\n    ensures result == false;",
            "ensures result == false;",
        ),
        (
            "ensures result == Option<T>::Some(value);",
            "ensures result == Option<T>::None;",
            "ensures result == Option<T>::None;",
        ),
        (
            "Option::Some(v) => v, Option::None => default",
            "Option::Some(v) => default, Option::None => default",
            "ensures result == (match o { Option::Some(v) => default, Option::None => default });",
        ),
        (
            "fn option_values::defaulted(x: i32) -> i32 {\n    ensures result == x;",
            "fn option_values::defaulted(x: i32) -> i32 {\n    ensures result == 0i32;",
            "ensures result == 0i32;",
        ),
        (
            "implies result == Option<u32>::Some(v + 1u32)",
            "implies result == Option<u32>::Some(v + 2u32)",
            "ensures forall (v: u32) { o == Option<u32>::Some(v) implies result == Option<u32>::Some(v + 2u32) };",
        ),
        (
            "o == Option<u32>::None implies result == Option<u32>::None",
            "o == Option<u32>::None implies result == Option<u32>::Some(0u32)",
            "ensures o == Option<u32>::None implies result == Option<u32>::Some(0u32);",
        ),
        // Without the requirement the `+ 1` can overflow and panic.
        (
            "    requires match o { Option::Some(v) => v, Option::None => 0u32 } < 4294967295u32;\n",
            "",
            "message: option_values::plus_one",
        ),
        // A second `?` that returned the first payload where `b` is `None`.
        (
            "b == Option<u32>::None implies result == Option<u32>::None",
            "b == Option<u32>::None implies result == Option<u32>::Some(x)",
            "ensures forall (x: u32) {",
        ),
        (
            "fn option_values::same<T: Copy>(o: Option<T>) -> Option<T> {\n    ensures result == o;",
            "fn option_values::same<T: Copy>(o: Option<T>) -> Option<T> {\n    ensures result == Option<T>::None;",
            "ensures result == Option<T>::None;",
        ),
        (
            "ensures result == Option<u32>::Some(x);",
            "ensures result == Option<u32>::None;",
            "ensures result == Option<u32>::None;",
        ),
        (
            "fn option_values::read_passed(o: Option<u32>) -> u32 {\n    ensures result == (match o { Option::Some(v) => v, Option::None => 0u32 });",
            "fn option_values::read_passed(o: Option<u32>) -> u32 {\n    ensures result == (match o { Option::Some(v) => v, Option::None => 1u32 });",
            "ensures result == (match o { Option::Some(v) => v, Option::None => 1u32 });",
        ),
    ] {
        assert!(OPTION_VALUE_SIDECAR.contains(before), "{before}");
        let invalid = OPTION_VALUE_SIDECAR.replacen(before, after, 1);
        // Recheck the mutated function and its dependencies, without proving
        // the fixture's unrelated functions again for every negative case.
        // `expected` is the text of the claim that fails, or, after `message: `,
        // the function the failure names.
        let function = match expected.strip_prefix("message: ") {
            Some(function) => function.to_string(),
            None => enclosing_fn(&invalid, expected),
        };
        let error = verify_rust_proof_after(&invalid, &prepared, &format!("fn {function}"))
            .expect_err("a claim the option program does not meet must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = match expected.strip_prefix("message: ") {
            Some(text) => text.to_string(),
            None => claims::named_in_failure(&invalid, &prepared, expected),
        };
        assert!(rendered.contains(&expected), "{rendered}");
    }
}

const RESULT_VALUE_SIDECAR: &str =
    include_str!("../design/charon-trial/result-values/results.click");

// A call nested in another call's arguments, `or_zero(ok_if(x, true))`, is
// a call step: its result is no local, and a proof names it by its call,
// `call(f, j).result`, counting the function's calls of `f`.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn charon_a_nested_call_result_is_named_by_its_call() {
    let p = Project::from_fixture("design/charon-trial/result-values");
    fs::write(p.root.join("borrow.click"), RESULT_VALUE_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    let proof = |claim: &str| {
        RESULT_VALUE_SIDECAR.replacen(
            "fn result_values::round(x: u32) -> u32 {\n    ensures result == x;\n}",
            &format!(
                "fn result_values::round(x: u32) -> u32 {{\n    ensures result == x;\n}} by {{\n    step_until(call(result_values::or_zero, 0).entry);\n    have {claim};\n}}"
            ),
            1,
        )
    };
    let named = proof("call(result_values::ok_if, 0).result == Result<u32, u8>::Ok(x)");
    assert_ne!(named, RESULT_VALUE_SIDECAR);
    verify_rust_function(&named, &prepared, "result_values::round")
        .unwrap_or_else(|error| panic!("{error:?}"));
    let false_claim = proof("call(result_values::ok_if, 0).result == Result<u32, u8>::Err(7u8)");
    assert!(verify_rust_function(&false_claim, &prepared, "result_values::round").is_err());
    let missing = proof("call(result_values::ok_if, 1).result == Result<u32, u8>::Ok(x)");
    let error = verify_rust_function(&missing, &prepared, "result_values::round")
        .expect_err("a call the function does not make is refused");
    let rendered =
        click::languages::rust::names::display_rust_names(&format!("{error}")).into_owned();
    assert!(rendered.contains("1 time(s)"), "{rendered}");
}

// A call has no result at the function's entry. Opening a definition there
// is refused, for a scalar and for an enum value.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: refreshes a Charon capture"]
fn a_call_result_is_refused_in_a_definition_opened_at_entry() {
    let p = Project::new(
        "pub enum Choice { Some(u32), None }
         fn same(x: u32) -> u32 { x }
         pub fn scalar(x: u32) -> u32 { let r = same(x); r }
         fn keep(x: Choice) -> Choice { x }
         pub fn choice(x: Choice) -> Choice { let r = keep(x); r }",
    );
    p.refresh().unwrap();
    let sidecar = r#"verifying "borrow.rs";
function same_value(a: u32) -> u32 { a }
function same_choice(a: Choice) -> Choice { a }
fn same(x: u32) -> u32 { ensures result == x; }
fn scalar(x: u32) -> u32 { ensures result == x; } by {
    step_until(function.exit);
    reveal(same_value(statement(0).call(0).result));
    close();
}
fn keep(x: Choice) -> Choice { ensures result == x; }
fn choice(x: Choice) -> Choice { ensures result == x; } by {
    step_until(function.exit);
    reveal(same_choice(statement(0).call(0).result));
    close();
}
"#;
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    for (function, call, refusal) in [
        (
            "scalar",
            "same_value(statement(0).call(0).result)",
            "has no recorded non-void result at `function.entry`",
        ),
        (
            "choice",
            "same_choice(statement(0).call(0).result)",
            "has no recorded non-void result at `function.entry`",
        ),
    ] {
        verify_rust_function(sidecar, &prepared, function)
            .unwrap_or_else(|error| panic!("{function}: {error:?}"));
        let at_entry = sidecar.replacen(call, &format!("old({call})"), 1);
        assert_ne!(at_entry, sidecar);
        let error = verify_rust_function(&at_entry, &prepared, function)
            .expect_err("a call has no result at the function's entry");
        assert!(error.message().contains(refusal), "{function}: {error:?}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: refreshes a Charon capture"]
fn rust_match_can_split_a_call_result_without_a_local() {
    let p = Project::new(
        "pub enum Choice { Some(u32), None }
         fn choose(x: u32) -> Choice {
             if x == 0 { Choice::None } else { Choice::Some(x) }
         }
         pub fn unwrap_value(x: u32) -> u32 {
             match choose(x) { Choice::Some(n) => n, Choice::None => 0 }
         }",
    );
    p.refresh().unwrap();
    let sidecar = r#"verifying "borrow.rs";
fn choose(x: u32) -> Choice {
    ensures result == (if x == 0u32 { Choice::None } else { Choice::Some(x) });
}
fn unwrap_value(x: u32) -> u32 { ensures result == x; } by {
    step_until(statement(0).call(choose, 0).entry);
    step();
    match statement(0).call(choose, 0).result {
        Choice::Some(payload) => { step_until(function.exit); close(); },
        Choice::None => { step_until(function.exit); close(); },
    }
}
"#;
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let output = p.cli(&["verify", "--trace-proof", "unwrap_value"]);
    let trace = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(trace.contains("proof trace"), "{trace}");
    assert!(!trace.contains("__rust_mir_"), "{trace}");
}

// A Rust `Result<u32, u8>` is Click's `Result<u32, u8>` in a contract, as an
// `Option` is: a function returning one, a `match` and an `if let` on one,
// and a caller composing two through their contracts. `r?` returns `r`'s
// `Err` unchanged or reads `Ok`'s payload, in generic code too. `unwrap` and
// `expect` require `Ok`, and `unwrap_or` is the library's.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3.5s in the parallel gate"]
fn charon_result_values_read_as_click_results() {
    let p = Project::from_fixture("design/charon-trial/result-values");
    fs::write(p.root.join("borrow.click"), RESULT_VALUE_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(RESULT_VALUE_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        (
            "ensures good == false implies result == Result<u32, u8>::Err(7u8);",
            "ensures good == false implies result == Result<u32, u8>::Err(8u8);",
            "ensures good == false implies result == Result<u32, u8>::Err(8u8);",
        ),
        // `?` returns the `Err` it met, not another.
        (
            "implies result == Result<u32, u8>::Err(e)",
            "implies result == Result<u32, u8>::Err(0u8)",
            "ensures forall (e: u8) { r == Result<u32, u8>::Err(e) implies result == Result<u32, u8>::Err(0u8) };",
        ),
        (
            "ensures result == Result<u32, u8>::Ok((x / 2u32) / 2u32);",
            "ensures result == Result<u32, u8>::Ok(x / 2u32);",
            "ensures result == Result<u32, u8>::Ok(x / 2u32);",
        ),
        (
            "fn result_values::same<T: Copy, E: Copy>(r: Result<T, E>) -> Result<T, E> {\n    ensures result == r;",
            "fn result_values::same<T: Copy, E: Copy>(r: Result<T, E>) -> Result<T, E> {\n    ensures result != r;",
            "ensures result != r;",
        ),
        // `unwrap` panics on `Err`: without the requirement the call's own
        // requirement fails.
        (
            "fn result_values::must(r: Result<u32, u8>) -> u32 {\n    requires exists (v: u32) { r == Result<u32, u8>::Ok(v) };\n",
            "fn result_values::must(r: Result<u32, u8>) -> u32 {\n",
            "message: result_values::must",
        ),
        // The payload is the witness only when the value is that variant.
        (
            "requires r == Result<u32, u8>::Ok(5u32);",
            "requires r == Result<u32, u8>::Err(5u8);",
            "message: result_values::must_say",
        ),
        (
            "ensures result == unwrap_or(r, d);",
            "ensures result == d;",
            "ensures result == d;",
        ),
    ] {
        assert!(RESULT_VALUE_SIDECAR.contains(before), "{before}");
        let invalid = RESULT_VALUE_SIDECAR.replacen(before, after, 1);
        // Recheck the mutated function and its dependencies, without proving
        // the fixture's unrelated functions again for every negative case.
        // `expected` is the text of the claim that fails, or, after `message: `,
        // the function the failure names.
        let function = match expected.strip_prefix("message: ") {
            Some(function) => function.to_string(),
            None => enclosing_fn(&invalid, expected),
        };
        let error = verify_rust_proof_after(&invalid, &prepared, &format!("fn {function}"))
            .expect_err("a claim the result program does not meet must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = match expected.strip_prefix("message: ") {
            Some(text) => text.to_string(),
            None => claims::named_in_failure(&invalid, &prepared, expected),
        };
        assert!(rendered.contains(&expected), "{rendered}");
    }
}

const RESULT_ERROR_SIDECAR: &str =
    include_str!("../design/charon-trial/result-errors/errors.click");

// A crate enum is a `Result`'s error type: `check` returns
// `Result<u32, ParseError>` built from either `ParseError` variant, `?`
// forwards whichever it met, and a nested `match` reads the error's variant
// and field. A caller's facts decide a callee's implication whose consequent
// equates two constructors: a clash refutes its antecedent, one variant
// equates the fields.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4.6s in the parallel gate"]
fn charon_result_errors_carry_a_crate_enum() {
    let p = Project::from_fixture("design/charon-trial/result-errors");
    fs::write(p.root.join("borrow.click"), RESULT_ERROR_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(RESULT_ERROR_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let describe = "ensures x == 0u32 implies result == 0u32;";
    let claim = claims::claim_prepared(RESULT_ERROR_SIDECAR, &prepared, describe);
    let expanded = click::surface::expand_program_prepared_claim_source_by_label(
        RESULT_ERROR_SIDECAR,
        &prepared,
        &claim,
    )
    .unwrap_or_else(|error| panic!("{}", error.report()));
    assert!(!expanded.contains("__rust_checked_"), "{expanded}");
    let claim = claims::claim_prepared(&expanded, &prepared, describe);
    click::surface::without_implicit_solve_for_claim(&claim, || {
        ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
            .map(|_| ())
            .map_err(|error| error.report())
    })
    .unwrap();
    for (before, after, expected) in [
        (
            "    ensures x == 0u32 implies result == Result<u32, ParseError>::Err(ParseError::Empty);\n    ensures x > 100u32 implies result == Result<u32, ParseError>::Err(ParseError::TooBig(x));\n    ensures x != 0u32 implies x <= 100u32 implies result == Result<u32, ParseError>::Ok(x);\n}\n\n// `?`",
            "    ensures x == 0u32 implies result == Result<u32, ParseError>::Err(ParseError::TooBig(x));\n    ensures x > 100u32 implies result == Result<u32, ParseError>::Err(ParseError::TooBig(x));\n    ensures x != 0u32 implies x <= 100u32 implies result == Result<u32, ParseError>::Ok(x);\n}\n\n// `?`",
            "ensures x == 0u32 implies result == Result<u32, ParseError>::Err(ParseError::TooBig(x));",
        ),
        (
            "fn describe(x: u32) -> u32 {\n    ensures x == 0u32 implies result == 0u32;",
            "fn describe(x: u32) -> u32 {\n    ensures x == 0u32 implies result == 1u32;",
            "ensures x == 0u32 implies result == 1u32;",
        ),
    ] {
        assert!(RESULT_ERROR_SIDECAR.contains(before), "{before}");
        let invalid = RESULT_ERROR_SIDECAR.replacen(before, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim the result program does not meet must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = claims::named_in_failure(&invalid, &prepared, expected);
        assert!(rendered.contains(&expected), "{rendered}");
    }
}

// `?` on a `Result` is read only when it keeps the error type, where
// `From::from` is the identity; a `Result` of another type is refused by
// name.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.1s in the parallel gate"]
fn rust_result_refuses_error_conversion_and_unsupported_payloads() {
    for (source, message) in [
        (
            "pub fn widen(r: Result<u32, u8>) -> Result<u32, u16> { let v = r?; Ok(v) }",
            "`?` that converts the error type with `From`",
        ),
        (
            "pub fn named(r: Result<u32, [u8; 2]>) -> u32 { match r { Ok(v) => v, Err(_) => 0 } }",
            "Result of a type other than",
        ),
    ] {
        let p = Project::new(source);
        let error = p.refresh().unwrap_err();
        assert!(error.contains(message), "expected {message}: {error}");
        assert!(!p.artifact("borrow.rs").exists());
    }
}

// A generic function lends an `Option<T>` local whose size it does not know. The
// callee's `owns *o` hands the whole value back written, so the next callee may
// read it, also in the next pass of a loop.
#[test]
fn charon_a_generic_option_is_lent_again_after_a_callee_wrote_it() {
    let source = include_str!("../design/charon-trial/generic-option-loans/loans.click");
    let p = Project::from_fixture("design/charon-trial/generic-option-loans");
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));

    // A callee that may leave the value unwritten ends what the loop head knows.
    let written = "    owns *o;\n    ensures *o == Option<T>::None;";
    let unwritten = "    consumes *o;\n    produces uninitialized(*o);";
    assert!(source.contains(written));
    let error = verify_rust_proof_after(
        &source.replace(written, unwritten),
        &prepared,
        "fn generic_option_loans::repeated<",
    )
    .expect_err("the next pass reads a value that may be unwritten");
    let report = error.report();
    assert!(
        report.contains("does not reach the loop-head state"),
        "{report}"
    );
}

// A loop runs beside a generic pair in two parts, one field and the rest. The
// pair is written after it only when both parts are.
#[test]
fn charon_a_loop_does_not_write_a_generic_field_beside_it() {
    let source = include_str!("../design/charon-trial/generic-option-loans/loans.click");
    let p = Project::from_fixture("design/charon-trial/generic-option-loans");
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    let paired = "fn generic_option_loans::paired<";
    verify_rust_proof_after(source, &prepared, paired)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    let written = "v: T) {\n    owns p.first;";
    let unwritten = "v: T) {\n    consumes p.first;\n    produces uninitialized(p.first);";
    assert!(source.contains(written));
    let error = verify_rust_proof_after(&source.replace(written, unwritten), &prepared, paired)
        .expect_err("`settle` reads a field that may be unwritten");
    let report = error.report();
    assert!(
        report.contains("the caller has not initialized every byte of it"),
        "{report}"
    );
}

const OPTION_REF_SIDECAR: &str = include_str!("../design/charon-trial/option-refs/refs.click");

// A reference to an `Option` reads, writes and matches one `Option` value. A
// borrowed local, of an enum, a type parameter or an integer, keeps its value
// in memory: a caller reads the value a callee wrote through `&mut`, never the
// one it held before the call.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.6s in the parallel gate"]
fn charon_option_references_read_and_write_through_borrows() {
    let p = Project::from_fixture("design/charon-trial/option-refs");
    fs::write(p.root.join("borrow.click"), OPTION_REF_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(OPTION_REF_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        (
            "    ensures result == old(*o);\n    ensures *o == Option<u32>::None;",
            "    ensures result == old(*o);\n    ensures *o == old(*o);",
            "ensures *o == old(*o);",
        ),
        (
            "ensures *o == Option<u32>::Some(x);",
            "ensures *o == Option<u32>::None;",
            "fn option_refs::fill(o: &mut Option<u32>, x: u32) {\n    owns *o;\n    ‸ensures *o == Option<u32>::None;",
        ),
        (
            "Option::Some(v) => v, Option::None => 0u32 });",
            "Option::Some(v) => v, Option::None => 1u32 });",
            "ensures result == (match *o { Option::Some(v) => v, Option::None => 1u32 });",
        ),
        (
            "fn option_refs::round(x: u32) -> u32 {\n    ensures result == x;",
            "fn option_refs::round(x: u32) -> u32 {\n    ensures result == 0u32;",
            "fn option_refs::round(x: u32) -> u32 {\n    ‸ensures result == 0u32;",
        ),
        // The value `o` held before `clear` wrote through the borrow.
        (
            "fn option_refs::cleared(x: u32) -> u32 {\n    ensures result == 0u32;",
            "fn option_refs::cleared(x: u32) -> u32 {\n    ensures result == x;",
            "fn option_refs::cleared(x: u32) -> u32 {\n    ‸ensures result == x;",
        ),
        (
            "fn option_refs::replaced<T: Copy>(a: T, b: T) -> T {\n    ensures result == b;",
            "fn option_refs::replaced<T: Copy>(a: T, b: T) -> T {\n    ensures result == a;",
            "ensures result == a;",
        ),
        (
            "fn option_refs::replaced_u32(a: u32, b: u32) -> u32 {\n    ensures result == b;",
            "fn option_refs::replaced_u32(a: u32, b: u32) -> u32 {\n    ensures result == a;",
            "ensures result == a;",
        ),
        (
            "fn option_refs::bumped() -> u32 {\n    ensures result == 7u32;",
            "fn option_refs::bumped() -> u32 {\n    ensures result == 1u32;",
            "ensures result == 1u32;",
        ),
    ] {
        assert!(OPTION_REF_SIDECAR.contains(before), "{before}");
        let invalid = OPTION_REF_SIDECAR.replacen(before, after, 1);
        // Recheck the mutated function and its dependencies, without proving
        // the fixture's unrelated functions again for every negative case.
        let function = enclosing_fn(&invalid, expected);
        let error = verify_rust_proof_after(&invalid, &prepared, &format!("fn {function}"))
            .expect_err("a claim the reference program does not meet must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = claims::named_in_failure(&invalid, &prepared, expected);
        assert!(rendered.contains(&expected), "{rendered}");
    }
}

const HELD_VALUE_SIDECAR: &str = include_str!("../design/charon-trial/held-values/held.click");

// A borrowed `Option` local's value after a call writes through the borrow
// is known only through the callee's contract about the local's object. Each
// claim closes by arithmetic that cites that fact, which a proof spells `o`
// (and, for `returned`, the value `make` returned, `<region>.result`); a
// claim the facts do not give fails.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4.8s in the parallel gate"]
fn charon_held_value_locals_are_spelled_by_name() {
    let p = Project::from_fixture("design/charon-trial/held-values");
    fs::write(p.root.join("borrow.click"), HELD_VALUE_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(HELD_VALUE_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for function in ["constructed", "returned"] {
        let before = format!(
            "fn held_values::{function}(x: u32) -> u32 {{\n    requires x >= 1u32;\n    ensures result < x;"
        );
        let after = format!(
            "fn held_values::{function}(x: u32) -> u32 {{\n    requires x >= 1u32;\n    ensures result + 1u32 < x;"
        );
        assert!(HELD_VALUE_SIDECAR.contains(&before), "{before}");
        let invalid = HELD_VALUE_SIDECAR.replacen(&before, &after, 1);
        let error =
            verify_rust_proof_after(&invalid, &prepared, &format!("fn held_values::{function}"))
                .expect_err("a claim the facts do not give must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(
            rendered.contains(&format!("(in held_values::{function})`")),
            "{rendered}"
        );
    }
}

// A held-value local named under `at` reads the local of the state that point
// selects, even after it has left scope: at `constructed`'s exit a proof can
// write `o` as it was when `shrink` was called, the spelling the verifier
// gives that fact.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Charon import"]
fn charon_held_value_local_lowers_at_a_point_after_its_scope() {
    let p = Project::from_fixture("design/charon-trial/held-values");
    let before = "    have size(Option<u32>::Some(x)) == x by { reveal(size(Option<u32>::Some(x))); close(); }\n}";
    let after = "    have size(Option<u32>::Some(x)) == x by { reveal(size(Option<u32>::Some(x))); close(); }
    step_until(function.exit);
    have size(at(statement(1).call(held_values::shrink, 0).entry, o)) == x by {
        rewrite(at(statement(1).call(held_values::shrink, 0).entry, o), Option<u32>::Some(x));
        close();
    }
    close();
}";
    assert!(HELD_VALUE_SIDECAR.contains(before), "{before}");
    let sidecar = HELD_VALUE_SIDECAR.replacen(before, after, 1);
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
}

const BOOL_FLAG_SIDECAR: &str = include_str!("../design/charon-trial/bool-flags/flag.click");

// A claim on a `bool` local and the program's own test of it are one fact:
// `found implies t == 8u32` holds on the pass whose guard says `!found`,
// with no step of its own. A false claim about the flag is still refused.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3.2s in the parallel gate"]
fn charon_bool_flag_claims_meet_their_tests() {
    let p = Project::from_fixture("design/charon-trial/bool-flags");
    fs::write(p.root.join("borrow.click"), BOOL_FLAG_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(BOOL_FLAG_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let invalid = BOOL_FLAG_SIDECAR.replacen(
        "invariant found implies t == 8u32;",
        "invariant found implies t == 7u32;",
        1,
    );
    assert_ne!(invalid, BOOL_FLAG_SIDECAR);
    assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
}

#[test]
fn charon_expansion_names_shadowed_slice_parameter_length_at_entry() {
    let project =
        Project::from_fixture("tests/fixtures/rust-verification/shadowed-slice-separation");
    let source = fs::read_to_string(project.root.join("borrow.click")).unwrap();
    let prepared = project.prepared().unwrap();
    // The contract's claim is named by its grouped `by`.
    let by = {
        let start = source.find("fn use_scalar").unwrap();
        start + source[start..].find("} by").unwrap() + 2
    };
    let line = source[..by].matches('\n').count() + 1;
    let column = by - source[..by].rfind('\n').map_or(0, |newline| newline + 1) + 1;
    let claim = &format!("{line}:{column}");
    verify_rust_function(&source, &prepared, "use_scalar").unwrap();
    let expanded =
        click::surface::expand_program_prepared_claim_source_by_label(&source, &prepared, claim)
            .unwrap_or_else(|error| panic!("{}", error.report()));
    assert!(
        expanded.contains("at(function.entry, memory("),
        "{expanded}"
    );
    click::surface::without_proof_search_for_claim(claim, || {
        verify_rust_function(&expanded, &prepared, "use_scalar").map_err(|error| error.report())
    })
    .unwrap_or_else(|error| panic!("{error}"));
}

const PROGRAM_BINDING_SIDECAR: &str =
    include_str!("../design/charon-trial/program-bindings/bindings.click");

// A Rust local named like a Click value is `program::name`: here the local
// `iterations` beside the loop's pass count `iterations`. The earlier
// language-named forms, `rust(name)` and `c(name)`, are refused with that
// replacement.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.9s in the parallel gate"]
fn charon_program_bindings_are_written_program_name() {
    let p = Project::from_fixture("design/charon-trial/program-bindings");
    fs::write(p.root.join("borrow.click"), PROGRAM_BINDING_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(PROGRAM_BINDING_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for old in ["rust", "c"] {
        let old_form = PROGRAM_BINDING_SIDECAR.replacen(
            "invariant program::iterations <= n;",
            &format!("invariant {old}(iterations) <= n;"),
            1,
        );
        assert_ne!(old_form, PROGRAM_BINDING_SIDECAR);
        let error = ProgramVerificationSession::new_program_prepared(&old_form, &prepared)
            .err()
            .expect("the language-named form is refused");
        assert!(
            error
                .to_string()
                .contains("a program binding is `program::iterations`"),
            "{error}"
        );
    }
}

// A refused back-edge member of a Rust loop prints the incremented value as
// `at(<iteration entry>, local) + 1u32`, a spelling a proof can write, never
// the compiler temporary that holds it (`__rust_mir_N`).
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.9s in the parallel gate"]
fn charon_refused_loop_member_names_no_compiler_temporary() {
    let p = Project::from_fixture("design/charon-trial/program-bindings");
    let doubled = PROGRAM_BINDING_SIDECAR.replacen(
        "invariant program::iterations == iterations;",
        "invariant program::iterations == 2 * iterations;",
        1,
    );
    assert_ne!(doubled, PROGRAM_BINDING_SIDECAR);
    fs::write(p.root.join("borrow.click"), &doubled).unwrap();
    let prepared = p.prepared().unwrap();
    let Err(error) = ProgramVerificationSession::new_program_prepared(&doubled, &prepared) else {
        panic!("a doubled pass count is not an invariant");
    };
    let rendered = format!("{error:?} {error}");
    assert!(rendered.contains("remained open"), "{rendered}");
    assert!(rendered.contains("+ 1u32"), "{rendered}");
    assert!(!rendered.contains("__rust_mir_"), "{rendered}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: every returned half needs a recoverable midpoint"]
fn charon_returned_splits_reject_unknown_midpoints() {
    for (root, source) in [
        (
            "ranges::shifted",
            "pub fn shifted<T>(v: &Vec<T>, n: usize, flag: bool) -> &[T] {
                let mid = if flag { n } else { 0 };
                v.split_at(mid + 1).1
            }",
        ),
        (
            "ranges::mixed",
            "pub fn mixed<'a, T>(v: &'a mut Vec<T>, w: &'a mut Vec<T>, n: &usize) -> (&'a mut [T], &'a mut [T]) {
            (v.split_at_mut(1).0, w.split_at_mut(*n + 1).1)
        }",
        ),
    ] {
        let p = Project::from_fixture("design/charon-trial/nested-splits");
        fs::write(p.root.join("ranges.rs"), source).unwrap();
        let (mut project, unit) = p.project_json();
        project["units"][unit]["crate"]["roots"] = serde_json::json!([root]);
        fs::write(p.project_file(), serde_json::to_vec(&project).unwrap()).unwrap();
        let error = p.refresh().unwrap_err();
        assert!(
            error.contains("each returned split field must have a vector origin"),
            "{source}: {error}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: a returned pair is lowered with no single half before it"]
fn charon_a_returned_pair_needs_no_earlier_half() {
    for (reference, split, offset) in [
        ("&", "split_at", "offset"),
        ("&mut ", "split_at_mut", "offset_mut"),
    ] {
        let p = Project::from_fixture("design/charon-trial/nested-splits");
        let signature = format!(
            "pair<T>(v: {reference}Vec<T>, start: usize, cut: usize) -> ({reference}[T], {reference}[T])"
        );
        fs::write(
            p.root.join("ranges.rs"),
            format!("pub fn {signature} {{ v.{split}(start).1.{split}(cut) }}"),
        )
        .unwrap();
        let (mut project, unit) = p.project_json();
        project["units"][unit]["crate"]["roots"] = serde_json::json!(["ranges::pair"]);
        fs::write(p.project_file(), serde_json::to_vec(&project).unwrap()).unwrap();
        let proof = |first: &str| {
            format!(
                "import click::rust::vec;\nverifying \"ranges.rs\";\nfn ranges::{signature} {{
                    requires start <= v.len();
                    requires cut <= v.len() - start;
                    ensures vec::{offset}<T>(result.0) == {first};
                }} by {{ step_until(function.exit); }}"
            )
        };
        fs::write(p.root.join("borrow.click"), proof("start")).unwrap();
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        ProgramVerificationSession::new_program_prepared(&proof("start"), &prepared)
            .unwrap_or_else(|error| panic!("{}", error.report()));
        let error = ProgramVerificationSession::new_program_prepared(&proof("cut"), &prepared)
            .map(|_| ())
            .expect_err("the first half starts at the outer midpoint");
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{}",
            error.report()
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: nested split bounds, siblings and writeback"]
fn charon_nested_split_loans_follow_the_original_vector() {
    check_split_claims(
        "design/charon-trial/nested-splits",
        include_str!("../design/charon-trial/nested-splits/ranges.click"),
        [
            ("halves", "result.1) == mid;", "result.1) == 0u64;"),
            ("exchange", "cut < v.len() - mid", "cut < v.len()"),
            ("exchange", "mid + cut, old(v[mid])", "cut, old(v[mid])"),
            ("inspect", "cut < v.len() - mid", "cut <= v.len() - mid"),
            ("take", "result == old(v[mid])", "result == old(v[0u64])"),
            (
                "take",
                "vec::set(old(*v), mid, Option<Box<T>>::None)",
                "old(*v)",
            ),
        ],
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: returned descendants preserve the root and every split bound"]
fn charon_deep_split_returns_preserve_the_selected_range() {
    check_split_claims(
        "design/charon-trial/deep-splits",
        include_str!("../design/charon-trial/deep-splits/ranges.click"),
        [
            ("window", "width <= v.len() - start", "width <= v.len()"),
            ("window_mut", "skip <= width", "skip <= v.len()"),
            ("pair", "result.0) == start", "result.0) == 0u64"),
            ("pair_mut", "start + cut", "cut"),
            ("present", "skip < width", "skip <= width"),
            (
                "take",
                "vec::set(old(*v), start + skip",
                "vec::set(old(*v), skip",
            ),
        ],
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: each returned split field follows its own backing"]
fn charon_returned_halves_keep_independent_vectors() {
    check_split_claims(
        "design/charon-trial/multi-splits",
        include_str!("../design/charon-trial/multi-splits/ranges.click"),
        [
            ("select", "result.1) == *b", "result.1) == *a"),
            ("select_mut", "j <= b.len()", "j <= a.len()"),
            ("inspect", "i < a.len()", "i <= a.len()"),
            ("exchange", "0u64 < j", "0u64 <= j"),
            ("exchange", "i, old(b[0u64])", "i, old(a[i])"),
            ("exchange", "0u64, old(a[i])", "0u64, old(b[0u64])"),
            (
                "take_second",
                "vec::set(old(*b), i, Option<Box<T>>::None)",
                "old(*b)",
            ),
        ],
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: computed element and split origins, panic checks and exact writeback"]
fn charon_computed_loan_origins_keep_entry_operands() {
    check_split_claims(
        "design/charon-trial/computed-origins",
        include_str!("../design/charon-trial/computed-origins/ranges.click"),
        [
            ("next", "i + 1u64 < v.len()", "i + 1u64 <= v.len()"),
            // A wrapped sum can be in bounds when Rust's addition panics.
            ("next_mut", "i + 1u64 <", "((i + 1u64) as uint64) <"),
            (
                "after_mut",
                "start + skip + 1u64 <",
                "((start + skip) as uint64) + 1u64 <",
            ),
            ("snapshot", "v[old(i) + 1u64] == x", "v[j + 1u64] == x"),
            (
                "take_after",
                "vec::set(old(*v), start + skip + 1u64",
                "vec::set(old(*v), start + skip",
            ),
            ("shifted", "result) == n + 1u64", "result) == n"),
            ("middle_mut", "requires lo <= hi;", ""),
            (
                "take_middle",
                "vec::set(old(*v), lo + (hi - lo) / 2u64",
                "vec::set(old(*v), (hi - lo) / 2u64",
            ),
            ("mixed", "n < b.len()", "n <= b.len()"),
            (
                "take_second",
                "vec::set(old(*b), n + 1u64",
                "vec::set(old(*b), n",
            ),
            ("lookup_next", "i < 18446744073709551615u64", "true"),
            (
                "take_if_present",
                "vec::set(old(*v), i + 1u64",
                "vec::set(old(*v), i",
            ),
            (
                "stride_mut",
                "9223372036854775807u64",
                "9223372036854775808u64",
            ),
            ("stride_mut", "0u64 < width", "0u64 <= width"),
            (
                "take_stride",
                "vec::set(old(*v), (i * 2u64) % old(v.len())",
                "vec::set(old(*v), i",
            ),
        ],
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: callee observations, bounds, forwarding and exact writeback"]
fn charon_observed_loan_origins_keep_entry_values() {
    check_split_claims(
        "design/charon-trial/observed-origins",
        include_str!("../design/charon-trial/observed-origins/ranges.click"),
        [
            ("middle", "requires 0u64 < v.len();", ""),
            ("middle_mut", "old(v[v.len() / 2u64])", "old(v[0u64])"),
            ("occupied", "result == false", "result == true"),
            (
                "take_middle",
                "vec::set(old(*v), old(v.len()) / 2u64",
                "vec::set(old(*v), 0u64",
            ),
            (
                "tail",
                "offset<T>(result) == v.len() / 2u64",
                "offset<T>(result) == 0u64",
            ),
            (
                "tail_mut",
                "offset_mut<T>(result) == old(v.len()) / 2u64",
                "offset_mut<T>(result) == 0u64",
            ),
            (
                "take_tail",
                "vec::set(old(*v), old(v.len()) / 2u64",
                "vec::set(old(*v), 0u64",
            ),
            (
                "at_length",
                "other.len() < v.len()",
                "other.len() <= v.len()",
            ),
            (
                "take_saved",
                "vec::set(old(*v), old(other.len())",
                "vec::set(old(*v), other.len()",
            ),
        ],
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: a native slice reborrow crosses the vector length read"]
fn charon_native_slice_reborrow_keeps_the_observed_vector_receiver() {
    assert_native_boundary_proof(
        "pub fn probe(v: &Vec<u32>) -> Option<&u32> { v.get(v.len() / 2) }",
        r#"import click::rust::vec;
           verifying "borrow.rs";
           fn probe(v: &Vec<u32>) -> Option<&u32> {
               ensures (match result { Option::None => true, Option::Some(p) => false })
                   implies old(v.len()) <= old(v.len()) / 2u64;
           } by { step_until(function.exit); }"#,
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: a length observed after a push cannot justify the entry index"]
fn charon_observed_loan_must_prove_its_entry_origin() {
    let p = Project::new(
        "pub fn after_push(v: &mut Vec<u32>) -> &mut u32 {
            v.push(7);
            let n = v.len();
            &mut v[n / 2]
        }",
    );
    p.refresh().unwrap();
    let source = r#"import click::rust::vec;
verifying "borrow.rs";
fn after_push(v: &mut Vec<u32>) -> &mut u32 {
    requires v.len() == 1u64;
    ensures *result == 7u32;
}"#;
    let error = verify_rust_function(source, &p.prepared().unwrap(), "after_push").unwrap_err();
    assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
    let report = error.report();
    assert!(
        report.contains("missing resource") && report.contains("element_loan"),
        "{report}"
    );
}

#[cfg(not(feature = "fast-gate"))]
fn check_split_claims<'a>(
    fixture: &str,
    source: &str,
    mutations: impl IntoIterator<Item = (&'a str, &'a str, &'a str)>,
) {
    let p = Project::from_fixture(fixture);
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    for (function, before, after) in mutations {
        let (head, start) = ['<', '(']
            .into_iter()
            .find_map(|delimiter| {
                let head = format!("fn ranges::{function}{delimiter}");
                source.find(&head).map(|start| (head, start))
            })
            .unwrap();
        let mut changed = source.to_string();
        let body = source[start..].split("\nfn ").next().unwrap();
        let at = start + body.find(before).unwrap();
        changed.replace_range(at..at + before.len(), after);
        let error = verify_rust_proof_after(&changed, &prepared, &head)
            .err()
            .unwrap_or_else(|| panic!("{function} verified with {before} changed to {after}"));
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{function} changing {before}: {}",
            error.report()
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: replay projections of the saved split result"]
fn charon_split_loan_tuple_projections_replay() {
    let source = include_str!("../design/charon-trial/split-loans/halves.click");
    let p = Project::from_fixture("design/charon-trial/split-loans");
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    verify_and_replay_rust_contract(
        source,
        &prepared,
        "0u64, vec::get(old(*v), old(v.len()) - 1));\n    ensures v.len() == old(v.len());\n} ‸by {",
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: disjoint generic slice bounds and exact writeback"]
fn charon_split_loans_preserve_both_updates() {
    let source = include_str!("../design/charon-trial/split-loans/halves.click");
    let p = Project::from_fixture("design/charon-trial/split-loans");
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    for (function, before, after) in [
        ("exchange", "i < mid", "i <= mid"),
        ("exchange", "j < v.len() - mid", "j < v.len()"),
        ("exchange", "mid + j, old(v[i])", "j, old(v[i])"),
        (
            "swap_ends",
            "vec::set(old(*v), old(v.len()) - 1, old(v[0u64]))",
            "old(*v)",
        ),
        (
            "swap_ends",
            "0u64, vec::get(old(*v), old(v.len()) - 1)",
            "0u64, old(v[0u64])",
        ),
        ("inspect", "mid < v.len()", "mid <= v.len()"),
    ] {
        let head = format!("fn halves::{function}<");
        let start = source.find(&head).unwrap();
        let mut changed = source.to_string();
        let at = start + source[start..].find(before).unwrap();
        changed.replace_range(at..at + before.len(), after);
        let error = verify_rust_proof_after(&changed, &prepared, &head)
            .expect_err("each index needs its own bound and each slot its own writeback");
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{function} changing {before}: {}",
            error.report()
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: optional returned loans selected by a boolean argument"]
fn charon_conditional_loans_write_back_only_the_selected_slot() {
    let source = include_str!("../design/charon-trial/conditional-loans/pick.click");
    let p = Project::from_fixture("design/charon-trial/conditional-loans");
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    for (function, before, after) in [
        (
            "take",
            "result == vec::get(old(*v), old(v.len()) - 1)",
            "result == vec::get(old(*v), 0u64)",
        ),
        (
            "take_from",
            "left == true implies *b == old(*b)",
            "left == true implies *b != old(*b)",
        ),
        (
            "take_from",
            "left == false implies *a == old(*a)",
            "left == false implies *a != old(*a)",
        ),
    ] {
        let head = format!("fn pick::{function}<");
        let start = source.find(&head).unwrap();
        let mut changed = source.to_string();
        let at = start + source[start..].find(before).unwrap();
        changed.replace_range(at..at + before.len(), after);
        let error = verify_rust_proof_after(&changed, &prepared, &head)
            .expect_err("the other endpoint or vector cannot supply this writeback");
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{function}: {}",
            error.report()
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: returned optional element loans and bounds"]
fn charon_optional_vector_loans_keep_bounds_and_backing() {
    let source = include_str!("../design/charon-trial/optional-loans/slots.click");
    let p = Project::from_fixture("design/charon-trial/optional-loans");
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    for (function, before, after) in [
        (
            "occupied",
            "v.len() <= i implies result == false",
            "v.len() <= i implies result == true",
        ),
        (
            "take",
            "old(v.len()) <= i implies *v == old(*v)",
            "old(v.len()) <= i implies *v != old(*v)",
        ),
        ("lookup", "ensures", "views *v; ensures"),
        ("lookup_mut", "ensures", "owns *v; ensures"),
    ] {
        let head = format!("fn slots::{function}<");
        let start = source.find(&head).unwrap();
        let mut changed = source.to_string();
        let at = start + source[start..].find(before).unwrap();
        changed.replace_range(at..at + before.len(), after);
        let error = verify_rust_proof_after(&changed, &prepared, &head)
            .expect_err("an incorrect result or missing backing must not verify");
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{function}: {}",
            error.report()
        );
    }

    // Integer slices use the native wide reference representation.
    assert_native_boundary_proof(
        "pub fn lookup(v: &Vec<u32>, i: usize) -> Option<&u32> { v.get(i) }",
        r#"import click::rust::vec;
           verifying "borrow.rs";
           fn lookup(v: &Vec<u32>, i: usize) -> Option<&u32> {
               ensures (match result { Option::None => true, Option::Some(p) => false })
                   implies v.len() <= i;
           } by { step_until(function.exit); }"#,
    );

    let ambiguous = Project::new(
        "pub fn bad(v: &Vec<Option<Box<u32>>>, flag: bool) -> Option<&Option<Box<u32>>> {
            if flag { v.first() } else { None }
        }",
    );
    let error = ambiguous.refresh().unwrap_err();
    assert!(error.contains("forwarded optional element loan"), "{error}");
}

#[cfg(not(feature = "fast-gate"))]
fn assert_returned_loans(p: &Project, source: &str, mutations: &[(&str, &str, &str)]) {
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    for &(function, before, after) in mutations {
        let head = format!("fn {function}<");
        let start = source.find(&head).unwrap();
        let at = start + source[start..].find(before).unwrap();
        let mut changed = source.to_owned();
        changed.replace_range(at..at + before.len(), after);
        let error = verify_rust_proof_after(&changed, &prepared, &head)
            .expect_err("the tag, projected resource and original index must agree");
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{function}: {}",
            error.report()
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: multiple borrowed variants and shared backing loans"]
fn charon_borrowed_alternatives_and_siblings_retain_their_sources() {
    let source = include_str!("../design/charon-trial/loan-groups/slots.click");
    let p = Project::from_fixture("design/charon-trial/loan-groups");
    assert_returned_loans(
        &p,
        source,
        &[
            (
                "slots::choose_mut",
                "Indexed(n, p) => n",
                "Indexed(n, p) => 0u64",
            ),
            (
                "slots::choose",
                "Indexed(n, p) => *p",
                "Indexed(n, p) => vec::get(old(*v), 0u64)",
            ),
            (
                "slots::take",
                "vec::set(old(*v), i,",
                "vec::set(old(*v), 0u64,",
            ),
            (
                "slots::pair",
                "*result.2 == old(v[j])",
                "*result.2 == old(v[i])",
            ),
            ("slots::tagged_pair", "}) == j;", "}) == i;"),
            (
                "slots::take_start",
                "vec::set(old(*v), mid,",
                "vec::set(old(*v), 0u64,",
            ),
            (
                "slots::pick_mut",
                "if left == true { i } else { j }, old(*v)",
                "if left == true { j } else { i }, old(*v)",
            ),
            (
                "slots::either_mut",
                "if left == true { i } else { j }) < v.len()",
                "if left == true { j } else { i }) < v.len()",
            ),
            (
                "slots::lookup",
                "vec::get(old(*v), if left == true { i } else { j })",
                "vec::get(old(*v), i)",
            ),
            (
                "slots::lookup_mut",
                "Result::Err(q) => q",
                "Result::Err(q) => 0",
            ),
            (
                "slots::take_selected",
                "vec::set(old(*v), if left == true { i } else { j },",
                "vec::set(old(*v), j,",
            ),
            (
                "slots::label_mut",
                "}) == old(v[i]);",
                "}) == vec::get(old(*v), 0u64);",
            ),
            (
                "slots::consume",
                "vec::set(old(*v), mid + j,",
                "vec::set(old(*v), j,",
            ),
            (
                "slots::across_mut",
                "requires j < v.len() - mid;",
                "requires j < v.len();",
            ),
            (
                "slots::again_mut",
                "*result.0 == old(v[j])",
                "*result.0 == old(v[i])",
            ),
            (
                "slots::exchange",
                "mid + j, old(v[i])",
                "mid + j, old(v[mid + j])",
            ),
        ],
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: returned shared and mutable loans across different result datatypes"]
fn charon_structural_loan_paths_keep_the_opening_and_writeback() {
    let source = include_str!("../design/charon-trial/structural-loans/slots.click");
    let p = Project::from_fixture("design/charon-trial/structural-loans");
    assert_returned_loans(
        &p,
        source,
        &[
            ("slots::lookup", "ensures", "views *v; ensures"),
            ("slots::find_mut", "ensures", "owns *v; ensures"),
            (
                "slots::lookup_mut",
                "Result::Err(n) => n",
                "Result::Err(n) => 0u64",
            ),
            (
                "slots::occupied",
                "v.len() <= i implies result == false",
                "v.len() <= i implies result == true",
            ),
            (
                "slots::take",
                "old(v.len()) <= i implies *v == old(*v)",
                "old(v.len()) <= i implies *v != old(*v)",
            ),
            (
                "slots::take",
                "vec::set(old(*v), i,",
                "vec::set(old(*v), 0u64,",
            ),
        ],
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: nested optional loans and expiry before a tag is inspected"]
fn charon_borrowed_result_wrappers_preserve_unopened_slots() {
    let p = Project::with_crate_roots(
        r#"pub fn enclose<T>(v: &Vec<T>, i: usize) -> Result<Option<&T>, usize> {
               Ok(v.get(i))
           }
           pub fn unpack<T>(v: &Vec<T>, i: usize) -> Option<&T> {
               match enclose(v, i) { Ok(Some(p)) => Some(p), _ => None }
           }
           pub fn count<T>(v: &Vec<Option<Box<T>>>, i: usize) -> usize {
               let _slot = enclose(v, i);
               v.len()
           }
           pub fn enclose_mut<T>(v: &mut Vec<T>, i: usize) -> Result<Option<&mut T>, usize> {
               Ok(v.get_mut(i))
           }
           pub fn unpack_mut<T>(v: &mut Vec<T>, i: usize) -> Option<&mut T> {
               match enclose_mut(v, i) { Ok(Some(p)) => Some(&mut *p), _ => None }
           }
           pub fn count_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> usize {
               let _slot = enclose_mut(v, i);
               v.len()
           }"#,
        &[
            "borrow::count",
            "borrow::count_mut",
            "borrow::unpack",
            "borrow::unpack_mut",
        ],
    );
    p.refresh().unwrap();
    assert_returned_loans(
        &p,
        r#"import click::rust::vec;
           verifying "borrow.rs";
           fn borrow::enclose<T>(v: &Vec<T>, i: usize) -> Result<Option<&T>, usize> {
               ensures (match result {
                   Result::Ok(r) => match r { Option::None => false, Option::Some(x) => true },
                   Result::Err(n) => false,
               }) implies i < vec::len(old(*v));
           } by { step_until(function.exit); }
           fn borrow::unpack<T>(v: &Vec<T>, i: usize) -> Option<&T> {
               ensures (match result { Option::None => false, Option::Some(x) => true })
                   implies i < vec::len(old(*v));
           } by {
               step_until(statement(0).call(0).entry);
               let { result: slot } = step();
               match slot {
                   Result::Ok(inside) => {
                       match inside {
                           Option::None => { step_until(function.exit); },
                           Option::Some(selected) => { step_until(function.exit); },
                       }
                   },
                   Result::Err(n) => { step_until(function.exit); },
               }
           }
           fn borrow::count<T>(v: &Vec<Option<Box<T>>>, i: usize) -> usize {
               ensures result == vec::len(old(*v));
           } by { step_until(function.exit); }
           fn borrow::enclose_mut<T>(v: &mut Vec<T>, i: usize) -> Result<Option<&mut T>, usize> {
               ensures *v == old(*v);
               ensures (match result {
                   Result::Ok(r) => match r { Option::None => false, Option::Some(x) => true },
                   Result::Err(n) => false,
               }) implies i < vec::len(old(*v));
           } by { step_until(function.exit); }
           fn borrow::unpack_mut<T>(v: &mut Vec<T>, i: usize) -> Option<&mut T> {
               ensures *v == old(*v);
               ensures (match result { Option::None => false, Option::Some(x) => true })
                   implies i < vec::len(old(*v));
           } by {
               step_until(statement(0).call(0).entry);
               let { result: slot } = step();
               match slot {
                   Result::Ok(inside) => {
                       match inside {
                           Option::None => { step_until(function.exit); },
                           Option::Some(selected) => { step_until(function.exit); },
                       }
                   },
                   Result::Err(n) => { step_until(function.exit); },
               }
           }
           fn borrow::count_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> usize {
               ensures result == vec::len(old(*v));
           } by { step_until(function.exit); }"#,
        &[
            ("borrow::unpack", "implies i <", "implies i >="),
            ("borrow::unpack_mut", "implies i <", "implies i >="),
        ],
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: a named borrowed field inside a returned tuple"]
fn charon_projected_result_keeps_the_instantiated_field_schema() {
    let p = Project::with_crate_roots(
        r#"pub enum Entry<'a, T> {
               Other(usize),
               Present { label: usize, at: &'a mut T },
               Empty,
           }
           pub fn lookup<T>(v: &mut Vec<T>, i: usize) -> Entry<'_, T> {
               match v.get_mut(i) {
                   Some(at) => Entry::Present { label: i, at },
                   None => Entry::Other(i),
               }
           }
           pub fn tagged<T>(v: &mut Vec<T>, i: usize) -> (usize, Entry<'_, T>) {
               (i, lookup(v, i))
           }
           pub fn relay<T>(v: &mut Vec<T>, i: usize) -> (usize, Entry<'_, T>) {
               tagged(v, i)
           }
           pub fn count<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> usize {
               let _guard = relay(v, i);
               v.len()
           }"#,
        &["borrow::count"],
    );
    p.refresh().unwrap();
    assert_returned_loans(
        &p,
        r#"import click::rust::vec;
           verifying "borrow.rs";
           fn borrow::lookup<T>(v: &mut Vec<T>, i: usize) -> borrow::Entry<T> {
               ensures *v == old(*v);
               ensures (match result {
                   borrow::Entry::Other(n) => false,
                   borrow::Entry::Present(k, p) => true,
                   borrow::Entry::Empty => false,
               }) implies i < vec::len(old(*v));
           } by {
               step_until(statement(0).call(0).entry);
               let { result: item } = step();
               match item {
                   Option::None => { step_until(function.exit); },
                   Option::Some(projected) => { step_until(function.exit); },
               }
           }
           fn borrow::tagged<T>(v: &mut Vec<T>, i: usize) -> (usize, borrow::Entry<T>) {
               ensures *v == old(*v);
               ensures result.0 == i;
               ensures (match result.1 {
                   borrow::Entry::Other(n) => false,
                   borrow::Entry::Present(k, p) => true,
                   borrow::Entry::Empty => false,
               }) implies i < vec::len(old(*v));
           } by { step_until(function.exit); }
           fn borrow::relay<T>(v: &mut Vec<T>, i: usize) -> (usize, borrow::Entry<T>) {
               ensures *v == old(*v);
               ensures result.0 == i;
               ensures (match result.1 {
                   borrow::Entry::Other(n) => false,
                   borrow::Entry::Present(k, p) => true,
                   borrow::Entry::Empty => false,
               }) implies i < vec::len(old(*v));
           } by { step_until(function.exit); }
           fn borrow::count<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> usize {
               ensures result == vec::len(old(*v));
           } by { step_until(function.exit); }"#,
        &[
            ("borrow::tagged", "implies i <", "implies i >="),
            ("borrow::relay", "result.0 == i", "result.0 == 0u64"),
        ],
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: using a reference in a returned product"]
fn charon_tuple_reference_result_retains_its_pointee() {
    let p = Project::with_crate_roots(
        r#"pub fn lookup<T>(a: &Vec<T>, i: usize) -> (usize, &T) { (i, &a[i]) }
           pub fn occupied<T>(a: &Vec<Option<Box<T>>>, i: usize) -> bool {
               let (_position, slot) = lookup(a, i);
               match slot { Some(_) => true, None => false }
           }

           pub fn lookup_mut<T>(a: &mut Vec<T>, i: usize) -> (usize, &mut T) { (i, &mut a[i]) }
           pub fn take<T>(a: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
               let (_position, slot) = lookup_mut(a, i);
               slot.take()
           }"#,
        &["borrow::occupied", "borrow::take"],
    );
    p.refresh().unwrap();
    let source = r#"import click::rust::vec;
           verifying "borrow.rs";

           fn borrow::lookup<T>(a: &Vec<T>, i: usize) -> (usize, &T) {
               requires i < a.len();
               ensures *result.1 == old(a[i]);
               ensures result.0 == i;
           } by { step_until(function.exit); }

           fn borrow::occupied<T>(a: &Vec<Option<Box<T>>>, i: usize) -> bool {
               requires i < a.len();
               ensures a[i] == Option<Box<T>>::None implies result == false;
               ensures a[i] != Option<Box<T>>::None implies result == true;
           }

           fn borrow::lookup_mut<T>(a: &mut Vec<T>, i: usize) -> (usize, &mut T) {
               requires i < a.len();
               ensures *result.1 == old(a[i]);
               ensures result.0 == i;
               ensures *a == old(*a);
           } by { step_until(function.exit); }

           fn borrow::take<T>(a: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
               requires i < a.len();
               ensures result == old(a[i]);
               ensures *a == vec::set(old(*a), i, Option<Box<T>>::None);
           }"#;
    assert_returned_loans(
        &p,
        source,
        &[
            ("borrow::lookup", "result.0 == i", "result.0 == 0u64"),
            (
                "borrow::occupied",
                "implies result == true",
                "implies result == false",
            ),
            (
                "borrow::take",
                "vec::set(old(*a), i,",
                "vec::set(old(*a), 0u64,",
            ),
        ],
    );

    // The location and expiry do not imply what the pointer holds.
    // Removing the callee's guarantee must break the caller's proof.
    let unpromised = source.replace("ensures *result.1 == old(a[i]);", "");
    let prepared = p.prepared().unwrap();
    let error = verify_rust_proof_after(&unpromised, &prepared, "fn borrow::take<")
        .expect_err("a caller needs the promised element value");
    assert_eq!(
        error.kind(),
        click::surface::ClickErrorKind::Proof,
        "{}",
        error.report()
    );

    // Reparse the actual text as well as lowering the raised AST. The
    // tuple pattern supplies the arity before the result's type is known.
    let records = check_project_round_trip(&p, "borrow.click");
    let mut raised = records
        .lines()
        .filter(|row| row.contains("(in borrow::occupied)"))
        .filter_map(|row| row.split('\t').nth(7));
    let index = raised
        .clone()
        .find(|text| text.ends_with(".result { (_0, _1) => _0 } == i"))
        .expect("the position from the returned tuple");
    let view = raised
        .find(|text| {
            text.starts_with("viewable(memory(") && text.contains(".result { (_0, _1) => _1 }")
        })
        .expect("the reference from the returned tuple");
    let mut replay = source.to_owned();
    let caller = "fn borrow::occupied<";
    let start = replay.find(caller).unwrap();
    let after = start + replay[start..].find('}').unwrap() + 1;
    replay.insert_str(
        after,
        &format!(
            " by {{
        step_until(statement(0).call(0).entry);
        step();
        have {index};
        have {view};
    }}"
        ),
    );
    verify_rust_proof_after(&replay, &prepared, caller)
        .unwrap_or_else(|error| panic!("{}", error.report()));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: independent tuple loans at non-consecutive fields"]
fn charon_product_loan_paths_skip_data_and_keep_their_element_types() {
    let p = Project::with_crate_roots(
        r#"pub fn assemble<'a, T, U>(
               a: &'a mut Vec<T>, b: &'a mut Vec<U>, c: &'a mut Vec<T>, i: usize
           ) -> (&'a mut [T], usize, &'a mut [U], &'a mut [T]) {
               (a.split_at_mut(i).1, i, b.split_at_mut(i).0, c.split_at_mut(i).1)
           }
           pub fn take<T, U>(
               a: &mut Vec<Option<Box<T>>>, b: &mut Vec<U>, c: &mut Vec<Option<Box<T>>>, i: usize
           ) -> Option<Box<T>> {
               let (_, _, _, tail) = assemble(a, b, c, i);
               let item = &mut tail[0];
               item.take()
           }"#,
        &["borrow::take"],
    );
    p.refresh().unwrap();
    assert_returned_loans(
        &p,
        r#"import click::rust::vec;
           verifying "borrow.rs";
           fn borrow::assemble<T, U>(a: &mut Vec<T>, b: &mut Vec<U>, c: &mut Vec<T>, i: usize)
               -> (&mut [T], usize, &mut [U], &mut [T]) {
               requires i <= a.len();
               requires i <= b.len();
               requires i <= c.len();
               ensures *a == old(*a);
               ensures *b == old(*b);
               ensures *c == old(*c);
               ensures result.1 == i;
               ensures vec::offset_mut<T>(result.0) == i;
               ensures vec::offset_mut<U>(result.2) == 0u64;
               ensures vec::offset_mut<T>(result.3) == i;
               ensures vec::width_mut<T>(result.3) == old(c.len()) - i;
           } by { step_until(function.exit); }
           fn borrow::take<T, U>(a: &mut Vec<Option<Box<T>>>, b: &mut Vec<U>, c: &mut Vec<Option<Box<T>>>, i: usize)
               -> Option<Box<T>> {
               requires i <= a.len();
               requires i <= b.len();
               requires i < c.len();
               ensures *a == old(*a);
               ensures *b == old(*b);
               ensures result == old(c[i]);
               ensures *c == vec::set(old(*c), i, Option<Box<T>>::None);
           }"#,
        &[(
            "borrow::take",
            "vec::set(old(*c), i,",
            "vec::set(old(*c), 0u64,",
        )],
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: returned references need a unique origin and a matching tag"]
fn charon_borrowed_results_require_the_original_reference() {
    for source in [
        "pub fn bad<T>(v: &Vec<T>, i: usize) -> Option<&T> {
            match v.get(i) { Some(_) => None, None => None }
        }",
        "pub fn bad<'a, T>(v: &'a mut Vec<T>, other: &'a mut T, i: usize) -> Result<&'a mut T, usize> {
            match v.get_mut(i) { Some(_) => Ok(other), None => Err(i) }
        }",
        "pub fn bad<'a, T>(v: &'a mut Vec<T>, other: &'a mut T, i: usize) -> Option<&'a mut T> {
            let mut item = v.get_mut(i);
            let alias = &mut item;
            *alias = Some(other);
            match item { Some(p) => Some(p), None => None }
        }",
        "pub enum Slot<R> { Missing, First(R), Other(usize, R) }
         pub fn bad<'a, T>(v: &'a mut Vec<T>, other: &'a mut T, i: usize, first: bool) -> Slot<&'a mut T> {
            match v.get_mut(i) {
                Some(p) => if first { Slot::First(p) } else { Slot::Other(i, other) },
                None => Slot::Missing,
            }
        }",
        "pub fn bad<'a, T>(v: &'a Vec<T>, other: &'a T, i: usize) -> Result<&'a T, &'a T> {
            match v.get(i) { Some(p) => Ok(p), None => Err(other) }
        }",
    ] {
        let error = Project::with_crate_roots(source, &["borrow::bad"]).refresh().unwrap_err();
        assert!(error.contains("forwarded optional element loan"), "{error}");
    }
    for (source, diagnostic) in [
        (
            "pub fn bad<'a, T>(v: &'a Vec<T>, other: &'a T, i: usize) -> (usize, &'a T) {
                (i, other)
            }",
            "each borrowed field of a returned tuple must forward a loan",
        ),
        (
            "pub fn bad<'a, T>(v: &'a Vec<T>, other: &'a T, i: usize) -> (&'a T, usize, &'a T) {
                (&v[0], i, other)
            }",
            "each borrowed field of a returned tuple must forward a loan",
        ),
    ] {
        let error = Project::with_crate_roots(source, &["borrow::bad"])
            .refresh()
            .unwrap_err();
        assert!(error.contains(diagnostic), "{error}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: expand and replay the two live mutable iterator items"]
fn charon_iterator_item_rewrites_keep_the_nested_pointee_type() {
    let source = include_str!("../design/charon-trial/iterator-loans/slots.click");
    let p = Project::from_fixture("design/charon-trial/iterator-loans");
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    // The match on the second item rewrites its result to Some(y),
    // where y points to an Option<Box<T>>. The type alone must reparse.
    verify_and_replay_rust_contract(
        source,
        &prepared,
        "0u64, old(v[1u64]));\n    ensures v.len() == old(v.len());\n} ‸by {",
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: borrowed generic iterator values and their element loans"]
fn charon_iterator_loans_outlive_the_cursor_and_require_backing() {
    let source = include_str!("../design/charon-trial/iterator-loans/slots.click");
    let p = Project::from_fixture("design/charon-trial/iterator-loans");
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    for (name, authority) in [
        ("shared", "views *v;"),
        ("exclusive", "owns *v;"),
        // A verified wrapper forwards these same obligations to its caller.
        ("occupied", "views *v;"),
        ("exchange", "owns *v;"),
    ] {
        let head = format!("fn loans::{name}<");
        let start = source.find(&head).unwrap();
        let at = start + source[start..].find('{').unwrap() + 1;
        let mut missing = source.to_string();
        missing.insert_str(at, authority);
        let error = verify_rust_proof_after(&missing, &prepared, &head)
            .expect_err("a vector header cannot grant access to its contents");
        let report = error.report();
        let report = click::languages::rust::names::display_rust_names(&report);
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{report}"
        );
        assert!(report.contains("Vec"), "{report}");
    }

    // An exhausted cursor cannot yield a second element. Check a false
    // claim independently of the positive two-call proof.
    let wrong = source.replacen("ensures result == true;", "ensures result == false;", 1);
    let error = verify_rust_proof_after(&wrong, &prepared, "fn loans::shared_one<")
        .expect_err("a second successful next on a singleton must not verify");
    assert_eq!(
        error.kind(),
        click::surface::ClickErrorKind::Proof,
        "{}",
        error.report()
    );

    // Rust permits the choice, but the caller has no unique backing
    // receiver to capture for a conditional return.
    let choice = Project::new(
        "pub fn choose<'a>(a: &'a Vec<Option<Box<u32>>>, b: &'a Vec<Option<Box<u32>>>, flag: bool) -> std::slice::Iter<'a, Option<Box<u32>>> {
            if flag { a.iter() } else { b.iter() }
        }",
    );
    let error = choice.refresh().unwrap_err();
    assert!(error.contains("must forward a single loan"), "{error}");

    let escaping = Project::new(
        "pub fn escape(v: &mut Vec<Option<Box<u32>>>) -> Option<&mut Option<Box<u32>>> { v.iter_mut().next() }",
    );
    let error = escaping.refresh().unwrap_err();
    assert!(error.contains("returning a loan inside a value"), "{error}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: generic removal and nested vector ownership"]
fn charon_vector_removal_preserves_order_and_moves_one_owner() {
    let source = include_str!("../design/charon-trial/vector-removal/slots.click");
    let p = Project::from_fixture("design/charon-trial/vector-removal");
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    for (function, before, after, reason) in [
        // An index equal to the length would panic.
        (
            "remove",
            "requires i < v.len();",
            "requires i <= v.len();",
            "Vec::remove",
        ),
        // The header alone does not cover the initialized elements.
        (
            "remove",
            "requires i < v.len();",
            "owns *v; requires i < v.len();",
            "Vec<T>",
        ),
        // Neither operation can duplicate the selected element.
        (
            "remove_slot",
            "requires i < v.len();",
            "produces Option<Box<T>>(result); produces Option<Box<T>>(result); requires i < v.len();",
            "must return",
        ),
        (
            "pop_slot",
            "ensures old(v.len())",
            "produces Option<Option<Box<T>>>(result); produces Option<Option<Box<T>>>(result); ensures old(v.len())",
            "must return",
        ),
    ] {
        let head = format!("fn removal::{function}<");
        let start = source.find(&head).unwrap();
        let offset = start + source[start..].find(before).unwrap();
        let mut invalid = source.to_owned();
        invalid.replace_range(offset..offset + before.len(), after);
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("invalid vector removal");
        let report = error.report();
        let report = click::languages::rust::names::display_rust_names(&report);
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{report}"
        );
        assert!(report.contains(reason), "{function}: {report}");
    }
}

#[cfg(not(feature = "fast-gate"))]
const OWNED_VECTORS: &str = include_str!("../design/charon-trial/owned-vectors/vecs.click");

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust vector ownership and negative contracts"]
fn charon_vectors_transfer_each_element_once() {
    let p = Project::from_fixture("design/charon-trial/owned-vectors");
    fs::write(p.root.join("borrow.click"), OWNED_VECTORS).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(OWNED_VECTORS, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    // With both calls under state selectors neither side supplies an
    // explicit enum type. Infer the element from the vector at that point.
    let selected = OWNED_VECTORS.replace(
        "    have 0u64 < vec::len(*from);",
        "    have old(from[0u64]) == at(function.entry, from[0u64]);\n    have 0u64 < vec::len(*from);",
    );
    assert_ne!(selected, OWNED_VECTORS);
    verify_rust_proof_after(&selected, &prepared, "fn owned_vectors::move_one<")
        .unwrap_or_else(|error| panic!("{}", error.report()));

    for (function, clauses) in [
        // Holding only the slot cannot authorize a push or pop.
        ("append", "owns *v;"),
        ("remove", "owns *v;"),
        ("length", "views *v;"),
        // Neither a view of x nor one retained copy of its owner suffices.
        ("append", "views T(x);"),
        ("append", "owns T(x);"),
        // Returning from a push cannot duplicate the buffer or element.
        (
            "single",
            "produces Vec<T>(result); produces Vec<T>(result);",
        ),
        ("single", "produces T(x);"),
        // A single pop produces at most one active element.
        (
            "remove",
            "produces Option<T>(result); produces Option<T>(result);",
        ),
        // Dropping the vector also consumes its unpopped payload.
        ("discard", "owns Option<Box<T>>(x);"),
        ("nested", "owns Option<Box<T>>(x);"),
    ] {
        let head = format!("fn owned_vectors::{function}<");
        let at = OWNED_VECTORS.find(&head).unwrap();
        let mut invalid = OWNED_VECTORS.to_string();
        invalid.insert_str(
            at + invalid[at..].find('{').unwrap() + 1,
            &format!("\n    {clauses}"),
        );
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("an invalid vector ownership contract must fail");
        let report = error.report();
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{clauses}: {report}"
        );
        assert!(report.contains(function), "{clauses}: {report}");
    }

    for (function, before, after, reason) in [
        (
            "append",
            "    requires v.len() < 18446744073709551615u64;\n",
            "",
            "Vec::push",
        ),
        (
            "last",
            "    requires 0u64 < v.len();\n",
            "",
            "Option::unwrap",
        ),
        // Knowing the sequence cannot manufacture another vector owner.
        (
            "round_trip",
            "have vec::len(v) == 0u64;",
            "fold(Vec<T>(v));",
            "abstract token",
        ),
        // A saved address does not let the caller open a pushed box.
        (
            "boxed",
            "have 0u64 < vec::len(v);",
            "unfold(Box<T>(ptr));",
            "owns Box<T>",
        ),
        // The first value stays in the vector when the second one is popped.
        (
            "owners",
            "ensures result == y;",
            "ensures result == x;",
            "owners",
        ),
    ] {
        let head = format!("fn owned_vectors::{function}<");
        let mut invalid = OWNED_VECTORS.to_string();
        let start = invalid.find(&head).unwrap();
        let at = start + invalid[start..].find(before).unwrap();
        invalid.replace_range(at..at + before.len(), after);
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("an invalid vector contract or proof must fail");
        let report = error.report();
        let report = click::languages::rust::names::display_rust_names(&report);
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{report}"
        );
        assert!(report.contains(reason), "{function}: {report}");
    }
}

#[cfg(not(feature = "fast-gate"))]
const RETURNED_ELEMENTS: &str =
    include_str!("../design/charon-trial/returned-elements/slots.click");

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon and compiler diagnostics for returned references"]
fn charon_returned_vector_loans_require_a_single_live_origin() {
    const ORIGIN: &str = "a returned reference must forward a single loan";
    for (source, diagnostic) in [
        // Valid Rust with no single supported loan and argument map.
        (
            "pub fn choose(v: &Vec<u32>, i: usize, j: usize, flag: bool) -> &u32 {
                 if flag { &v[i] } else { &v[j] }
             }",
            ORIGIN,
        ),
        (
            "pub fn next(v: &mut Vec<u32>, mut i: usize) -> &mut u32 { i += 1; &mut v[i] }",
            ORIGIN,
        ),
        (
            "pub fn next(v: &mut Vec<u32>, i: usize) -> &mut u32 {
                let mut j = i;
                let r = &mut j;
                *r = 0;
                &mut v[j + 1]
            }",
            ORIGIN,
        ),
        (
            "pub fn len(v: &Vec<u32>) -> usize { v.len() - 1 }
             pub fn middle(v: &Vec<u32>) -> &u32 { &v[len(v) / 2] }",
            ORIGIN,
        ),
        (
            "pub fn next<'a>(v: &'a mut Vec<u32>, i: &usize) -> &'a mut u32 { &mut v[*i + 1] }",
            ORIGIN,
        ),
        ("pub fn identity(v: &u32) -> &u32 { v }", ORIGIN),
        // Rustc checks lifetime and aliasing before import.
        (
            "pub fn bad<'a>(v: Vec<u32>, i: usize) -> &'a u32 { &v[i] }",
            "cannot return value referencing function parameter",
        ),
        (
            "fn slot(v: &mut Vec<u32>, i: usize) -> &mut u32 { &mut v[i] }
             pub fn bad(v: &mut Vec<u32>, i: usize) {
                 let first = slot(v, i);
                 let second = slot(v, i);
                 *first = *second;
             }",
            "cannot borrow `*v` as mutable more than once",
        ),
        (
            "fn slot(v: &Vec<u32>, i: usize) -> &u32 { &v[i] }
             pub fn bad(v: &mut Vec<u32>, i: usize) -> u32 {
                 let r = slot(v, i);
                 v.push(3);
                 *r
             }",
            "cannot borrow `*v` as mutable because it is also borrowed as immutable",
        ),
    ] {
        let error = Project::new(source).refresh().unwrap_err();
        assert!(error.contains(diagnostic), "{source}: {error}");
    }
}

/// A cursor behind a mutable reference may not come to hold another
/// vector's loan: writes through it would be charged to the first vector.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon for exchanged iterator loans"]
fn charon_a_mutable_reference_cannot_exchange_the_loan_it_holds() {
    const HELPERS: &str = "use std::slice::{Iter, IterMut};
        pub fn step<T>(it: &mut IterMut<'_, Option<Box<T>>>, n: &mut u32) { *n = 1; }
        pub fn count<T>(v: &mut Vec<Option<Box<T>>>, n: &mut usize) { *n = v.len(); }
        pub fn exchange<T>(a: &mut T, b: &mut T) { std::mem::swap(a, b); }
        pub fn put<T>(a: &mut T, b: T) { *a = b; }
        pub fn around<T, U>(a: &mut T, _u: &mut U, b: &mut T) { std::mem::swap(a, b); }
        pub fn apart<T, U>(_a: &mut T, _b: &mut U) {}
    ";
    let import = |source: &str| {
        let p = Project::isolated(source);
        fs::write(
            p.project_file(),
            r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}},
                "crate": {"name": "borrow", "edition": "2021", "features": [],
                    "roots": ["borrow::f", "borrow::step", "borrow::count", "borrow::exchange", "borrow::put",
                    "borrow::around", "borrow::apart"],
                    "files": ["borrow.rs"]}}}}"#,
        )
        .unwrap();
        p.refresh()
    };
    let both = "let mut a = v.iter_mut(); let mut b = w.iter_mut();";
    let caller = |body: &str| {
        format!(
            "{HELPERS} pub fn f<T>(v: &mut Vec<Option<Box<T>>>, w: &mut Vec<Option<Box<T>>>, x: &mut Option<Box<T>>) {{
                 {body} if let Some(s) = a.next() {{ std::mem::swap(s, x); }}
             }}"
        )
    };
    let halves = |body: &str| {
        format!(
            "{HELPERS} pub fn suffix<T>(v: &mut Vec<T>, mid: usize) -> &mut [T] {{
                 let (_, r) = v.split_at_mut(mid);
                 r
             }}
             pub fn both<'a, T>(v: &'a mut Vec<T>, w: &'a mut Vec<T>) -> (&'a mut [T], &'a mut [T]) {{
                 (v.split_at_mut(1).0, w.split_at_mut(1).1)
             }}
             pub fn f<T>(v: &mut Vec<Option<Box<T>>>, w: &mut Vec<Option<Box<T>>>, x: &mut Option<Box<T>>) {{
                 {body}
             }}"
        )
    };
    for source in [
        caller(&format!("{both} std::mem::swap(&mut a, &mut b);")),
        caller("let mut a = v.iter_mut(); let r = &mut a; *r = w.iter_mut();"),
        caller(
            "let mut a = v.iter_mut(); let o = Some(&mut a);
             if let Some(r) = o { *r = w.iter_mut(); }",
        ),
        // The slices exchanged before either cursor exists.
        caller(
            "let mut p: &mut [Option<Box<T>>] = v; let mut q: &mut [Option<Box<T>>] = w;
             std::mem::swap(&mut p, &mut q); let mut a = p.iter_mut();",
        ),
        caller(
            "let mut p: &mut [Option<Box<T>>] = v; let q: &mut [Option<Box<T>>] = w;
             { let r = &mut p; *r = q; } let mut a = p.iter_mut();",
        ),
        // A generic body shows no loan in its `T`, so its caller is refused.
        caller(&format!("{both} exchange(&mut a, &mut b);")),
        caller("let mut a = v.iter_mut(); let b = w.iter_mut(); put(&mut a, b);"),
        caller(
            "let mut p: &mut [Option<Box<T>>] = v; let mut q: &mut [Option<Box<T>>] = w;
             exchange(&mut p, &mut q); let mut a = p.iter_mut();",
        ),
        caller(&format!("{both} let mut n = 1; around(&mut a, &mut n, &mut b);")),
        // Halves of two vectors, alone and in the tuple a split returns.
        halves("let (mut l, _) = v.split_at_mut(1); let (mut m, _) = w.split_at_mut(1);
                std::mem::swap(&mut l, &mut m); std::mem::swap(&mut l[0], x);"),
        halves("let (mut l, _) = v.split_at_mut(1); let (mut m, _) = w.split_at_mut(1);
                exchange(&mut l, &mut m); std::mem::swap(&mut l[0], x);"),
        halves("let (mut l, _) = v.split_at_mut(1); let (m, _) = w.split_at_mut(1);
                { let r = &mut l; *r = m; } std::mem::swap(&mut l[0], x);"),
        halves("let mut p = v.split_at_mut(1); { let r = &mut p; *r = w.split_at_mut(1); }
                std::mem::swap(&mut p.0[0], x);"),
        // A half split again, and a half another function returned.
        halves("let (_, r) = v.split_at_mut(1); let (mut l, _) = r.split_at_mut(1);
                let (_, r) = w.split_at_mut(1); let (mut m, _) = r.split_at_mut(1);
                std::mem::swap(&mut l, &mut m); std::mem::swap(&mut l[0], x);"),
        halves("let mut l = suffix(v, 1); let mut m = suffix(w, 1);
                std::mem::swap(&mut l, &mut m); std::mem::swap(&mut l[0], x);"),
        // One call returned both halves, each from its own vector.
        halves("let (mut l, mut r) = both(v, w); std::mem::swap(&mut l, &mut r);"),
        halves("let (mut l, r) = both(v, w); { let q = &mut l; *q = r; }"),
        halves("let (l, r) = both(v, w); let mut m = r; let mut n = l; exchange(&mut m, &mut n);"),
        // Only one side's loan is opened here.
        format!(
            "{HELPERS} pub fn f<'a, T>(v: &'a mut Vec<Option<Box<T>>>, b: &mut IterMut<'a, Option<Box<T>>>) {{
                 let mut a = v.iter_mut(); std::mem::swap(&mut a, b);
             }}"
        ),
        // A function that exchanges its caller's loans, or returns the wrong one.
        format!(
            "{HELPERS} pub fn f<'a, T>(a: &mut IterMut<'a, Option<Box<T>>>, b: &mut IterMut<'a, Option<Box<T>>>) {{
                 std::mem::swap(a, b);
             }}"
        ),
        format!(
            "{HELPERS} pub fn f<'a, T>(a: &mut IterMut<'a, Option<Box<T>>>, b: IterMut<'a, Option<Box<T>>>) {{ *a = b; }}"
        ),
        format!(
            "{HELPERS} pub fn f<'a, T>(a: &mut IterMut<'a, Option<Box<T>>>, w: &'a mut Vec<Option<Box<T>>>) {{
                 *a = w.iter_mut();
             }}"
        ),
        format!(
            "{HELPERS} pub fn f<'a, T>(v: &'a mut Vec<Option<Box<T>>>, w: &'a mut Vec<Option<Box<T>>>) -> IterMut<'a, Option<Box<T>>> {{
                 {both} std::mem::swap(&mut a, &mut b); a
             }}"
        ),
    ] {
        let error = import(&source).unwrap_err();
        assert!(
            error.contains("ambiguous loan through a reference assignment"),
            "{source}: {error}"
        );
    }
    for source in [
        caller(both),
        caller("let mut a = v.iter_mut(); let mut n = 0; step(&mut a, &mut n);"),
        caller("let mut n = 1; let mut m = 2; exchange(&mut n, &mut m); let mut a = v.iter_mut();"),
        // Values of two type parameters cannot be exchanged.
        caller("let mut a = v.iter_mut(); let mut n = 1; apart(&mut a, &mut n);"),
        caller(&format!("{both} apart(&mut a, &mut b);")),
        // Halves of one vector share its loan, and each keeps its own offset.
        halves(
            "let (mut l, mut r) = v.split_at_mut(1); std::mem::swap(&mut l, &mut r);
                std::mem::swap(&mut l[0], x);",
        ),
        halves("let (l, r) = v.split_at_mut(1); std::mem::swap(&mut l[0], &mut r[0]);"),
        halves("let (l, r) = both(v, w); std::mem::swap(&mut l[0], &mut r[0]);"),
        halves(
            "let (_, r) = both(v, w); let (mut m, mut n) = r.split_at_mut(1);
                std::mem::swap(&mut m, &mut n);",
        ),
        // Rust freezes both vectors until the last shared cursor ends.
        format!(
            "{HELPERS} pub fn f<T>(v: &Vec<Option<Box<T>>>, w: &Vec<Option<Box<T>>>) -> bool {{
                 let mut a = v.iter(); let mut b = w.iter(); exchange(&mut a, &mut b);
                 match a.next() {{ Some(_) => true, None => false }}
             }}"
        ),
    ] {
        import(&source).unwrap_or_else(|error| panic!("{source}: {error}"));
    }
}

/// Storing the right half behind a reference to the left moves its offset too,
/// so a write through the left local is a write to the right half.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon and proofs for a stored vector half"]
fn charon_a_stored_vector_half_keeps_its_offset() {
    let p = Project::isolated(
        "pub fn f<T>(v: &mut Vec<Option<Box<T>>>, x: &mut Option<Box<T>>) {
    let (mut l, r) = v.split_at_mut(1);
    { let q = &mut l; *q = r; }
    std::mem::swap(&mut l[0], x);
}
",
    );
    fs::write(
        p.project_file(),
        r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}},
            "crate": {"name": "borrow", "edition": "2021", "features": [],
                "roots": ["borrow::f"], "files": ["borrow.rs"]}}}}"#,
    )
    .unwrap();
    let sidecar = r#"import click::rust::vec;
verifying "borrow.rs";
resource payload<T>(x: T) { owns T(x); }
fn borrow::f<T>(v: &mut Vec<Option<Box<T>>>, x: &mut Option<Box<T>>) {
    requires v.len() == 2u64;
    ensures *v == vec::set(old(*v), 1u64, old(*x));
} by {
    step_until(statement(2).call(0).entry);
    let { result: a } = step();
    step_until(statement(2).call(1).entry);
    have separate(memory(*v), memory(*a));
    have separate(memory(*x), memory(*a));
    step();
    have *x == at(statement(2).call(0).effect, *a);
    fold(payload<Option<Box<T>>>(*x));
    unfold(payload<Option<Box<T>>>(*x));
    fold(payload<Option<Box<T>>>(*a));
    unfold(payload<Option<Box<T>>>(*a));
    step_until(function.exit);
}
"#;
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let left = sidecar.replace("set(old(*v), 1u64", "set(old(*v), 0u64");
    assert!(ProgramVerificationSession::new_program_prepared(&left, &prepared).is_err());
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust returned element loans and negative contracts"]
fn charon_returned_vector_loans_keep_their_origin_and_authority() {
    use click::surface::ClickErrorKind::{Proof, Syntax};
    let p = Project::from_fixture("design/charon-trial/returned-elements");
    fs::write(p.root.join("borrow.click"), RETURNED_ELEMENTS).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(RETURNED_ELEMENTS, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    const BOUND: &str = "requires i < v.len();";
    for (function, before, after, kind, reason) in [
        // Bounds are obligations at each boundary, including a literal in a wrapper.
        ("element", BOUND, "", Proof, "Vec::index<"),
        ("element_mut", BOUND, "", Proof, "Vec::index_mut<"),
        ("forward", BOUND, "", Proof, "returned_elements::element<"),
        ("take", BOUND, "", Proof, "returned_elements::element_mut<"),
        ("occupied", BOUND, "", Proof, "returned_elements::element<"),
        (
            "first_mut",
            "requires 0u64 < v.len();",
            "",
            Proof,
            "returned_elements::at_mut",
        ),
        (
            "element",
            "ensures *result == v[i];",
            "ensures *result != v[i];",
            Proof,
            "ensures *result !=",
        ),
        (
            "element_mut",
            "ensures *result == old(v[i]);",
            "ensures *result != old(v[i]);",
            Proof,
            "ensures *result != old(",
        ),
        // A header alone cannot grant access to its buffer.
        (
            "element",
            BOUND,
            "views *v; requires i < v.len();",
            Proof,
            "views Vec<",
        ),
        (
            "slot_mut",
            "requires n < items.len();",
            "owns *items; requires n < items.len();",
            Proof,
            "owns Vec<",
        ),
        (
            "take",
            BOUND,
            "owns *v; requires i < v.len();",
            Proof,
            "owns Vec<",
        ),
        (
            "occupied",
            BOUND,
            "views *v; requires i < v.len();",
            Proof,
            "views Vec<",
        ),
        // A shared view grants neither a write nor a fresh owner.
        (
            "take",
            BOUND,
            "views *v; views Vec<Option<Box<T>>>(*v); requires i < v.len();",
            Proof,
            "owns v[",
        ),
        (
            "occupied",
            BOUND,
            "views *v; views Vec<Option<Box<T>>>(*v); produces Vec<Option<Box<T>>>(*v); requires i < v.len();",
            Proof,
            "owns Vec<",
        ),
        // Taking a slot replaces its old value and transfers the option once.
        (
            "take",
            "ensures v[i] == Option<Box<T>>::None;",
            "ensures v[i] == old(v[i]);",
            Proof,
            "ensures click::rust::vec::get(*v, i) ==",
        ),
        (
            "take",
            BOUND,
            "produces Option<Box<T>>(result); produces Option<Box<T>>(result); requires i < v.len();",
            Proof,
            "must return `Option<Box<T>>(result)`",
        ),
        // The loan follows its actual input and the saved index.
        (
            "second",
            "ensures *result == b[i];",
            "requires i < _a.len(); ensures *result == _a[i];",
            Proof,
            "click::rust::vec::get(*_a, i)",
        ),
        (
            "snapshot",
            "ensures v[old(i)] == x;",
            "ensures v[j] == x;",
            Proof,
            "click::rust::vec::get(*v, j) == x",
        ),
        (
            "read",
            "result == old(*b)",
            "result == other",
            Proof,
            "if result == other",
        ),
        (
            "touch",
            "ensures **result == 7u32;",
            "ensures **result == 3u32;",
            Proof,
            "ensures **result == 3u32",
        ),
        // A write before return invalidates the previous payload.
        (
            "changed",
            "have **ptr == 7u32;",
            "unfold(Box<u32>(*ptr));\n    have *p == 3u32;\n    fold(Box<u32>(*ptr));",
            Proof,
            "could not establish `*p == 3u32`",
        ),
        // The implicit contract does not make these keywords available to a body.
        (
            "element",
            BOUND,
            "views *v; views Vec<T>(*v) as backing; projects element_view<Vec<T>, T>(result, old(*v)) from backing; requires i < v.len();",
            Syntax,
            "projects requires an assumed function interface",
        ),
        (
            "element_mut",
            BOUND,
            "moves_out T(*result); requires i < v.len();",
            Syntax,
            "moves_in and moves_out require an assumed function interface",
        ),
    ] {
        let head = format!("fn returned_elements::{function}");
        let mut invalid = RETURNED_ELEMENTS.to_string();
        let start = invalid.find(&head).unwrap();
        let body = invalid[start..].split("\nfn ").next().unwrap();
        let at = start + body.find(before).unwrap();
        invalid.replace_range(at..at + before.len(), after);
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("an invalid returned loan must fail");
        let report = error.report();
        let report = click::languages::rust::names::display_rust_names(&report);
        assert_eq!(error.kind(), kind, "{function}: {report}");
        assert!(report.contains(reason), "{function}: {report}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust returned element loan certificates"]
fn charon_returned_vector_loan_proofs_expand_and_replay() {
    replay_rust_functions(
        "returned-elements",
        RETURNED_ELEMENTS,
        &[
            "element",
            "element_mut",
            "take",
            "occupied",
            "slot",
            "slot_mut",
            "forward",
            "forward_mut",
            "take_if_full",
            "read",
            "update",
            "snapshot",
            "dual",
            "bypass",
            "edit_cell",
            "read_cell",
            "flag",
            "extract",
            "touch",
            "changed",
            "first",
            "at_mut",
            "first_mut",
            "replace_first",
            "inspect",
            "inspect_then_write",
            "second",
            "second_read",
            "choose_mut",
            "update_right",
            "set",
            "set_again",
            "take_next",
        ],
    );
}

#[cfg(not(feature = "fast-gate"))]
const BORROWED_VECTORS: &str = include_str!("../design/charon-trial/borrowed-vectors/slots.click");

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust element loans and negative contracts"]
fn charon_vector_loans_require_authority_and_restore_one_slot() {
    let p = Project::from_fixture("design/charon-trial/borrowed-vectors");
    fs::write(p.root.join("borrow.click"), BORROWED_VECTORS).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(BORROWED_VECTORS, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    const BOUND: &str = "requires i < v.len();";
    for (function, before, after, reason) in [
        ("read", BOUND, "", "Vec::index"),
        ("write", BOUND, "", "Vec::index_mut"),
        (
            "read_cell",
            "requires j < vec::len(v[i]);",
            "",
            "Vec::index",
        ),
        (
            "edit_cell",
            "requires j < vec::len(v[i]);",
            "",
            "Vec::index_mut",
        ),
        // A later mutation must not change the value read on the shared loan.
        (
            "replace_word",
            "ensures result == old(vec::get(v[i], j));",
            "ensures result == x;",
            "ensures result ==",
        ),
        (
            "replace_copy",
            "ensures result == old(v[i]);",
            "ensures result == b;",
            "ensures result ==",
        ),
        // A reference to the vector header carries no permission to index its buffer.
        (
            "occupied",
            BOUND,
            "views *v; requires i < v.len();",
            "views Vec<",
        ),
        ("take", BOUND, "owns *v; requires i < v.len();", "owns Vec<"),
        // A shared loan cannot manufacture an owner or replace the mutable one.
        (
            "occupied",
            BOUND,
            "views *v; views Vec<Option<Box<T>>>(*v); produces Vec<Option<Box<T>>>(*v); requires i < v.len();",
            "owns Vec<",
        ),
        (
            "take",
            BOUND,
            "views *v; views Vec<Option<Box<T>>>(*v); requires i < v.len();",
            "write ownership required",
        ),
        // When i == j, taking the first slot also changes the second.
        (
            "pair",
            "ensures v.len() == old(v.len());",
            "ensures v[j] == old(v[j]);",
            "ensures click::rust::vec::get(*v, j) ==",
        ),
        // Extraction transfers the previous contents exactly once.
        (
            "take",
            BOUND,
            "produces Option<Box<T>>(result); produces Option<Box<T>>(result); requires i < v.len();",
            "must return `Option<Box<T>>(result)`",
        ),
        (
            "take",
            "ensures v[i] == Option<Box<T>>::None;",
            "ensures v[i] == old(v[i]);",
            "ensures click::rust::vec::get(*v, i) ==",
        ),
        (
            "read",
            "ensures result == v[i];",
            "ensures result != v[i];",
            "ensures result !=",
        ),
        // A shared read returns the box payload in the Some arm. The write
        // changes that payload even though the slot still holds the same box.
        (
            "inline_read",
            "result == old(*b)",
            "result == other",
            "if result == other",
        ),
        ("update", "=> (*b == x)", "=> (*b != x)", "if *b != x"),
        (
            "read_right",
            "result == old(p.right)",
            "result == old(p.left)",
            "old(p.left)",
        ),
        ("write_right", "p.right == x", "p.left == x", "p.left"),
        (
            "write_right",
            "p.left == old(p.left)",
            "p.right == old(p.right)",
            "old(p.right)",
        ),
        // The nested box moved to the callee. Preserving the vector
        // header cannot give the caller back a second owner of x.
        (
            "update_boxed",
            "consumes Box<u32>(x);",
            "owns Box<u32>(x);",
            "owns Box<u32>(x)",
        ),
        // The input has either moved into the box or been dropped.
        (
            "update",
            BOUND,
            "owns T(x); requires i < v.len();",
            "owns T(x)",
        ),
        (
            "exchange",
            BOUND,
            "views Option<Box<T>>(x); requires i < v.len();",
            "owns Option<Box<T>>(x)",
        ),
        (
            "held",
            "ensures *_p == old(*_p);",
            "ensures *o == old(*o);",
            "ensures *o == old(*o)",
        ),
    ] {
        let head = format!("fn borrowed_vectors::{function}");
        let mut invalid = BORROWED_VECTORS.to_string();
        let start = invalid.find(&head).unwrap();
        let at = start + invalid[start..].find(before).unwrap();
        invalid.replace_range(at..at + before.len(), after);
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("an invalid vector loan must fail");
        let report = error.report();
        let report = click::languages::rust::names::display_rust_names(&report);
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{report}"
        );
        assert!(report.contains(reason), "{function}: {report}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust vector loan certificates"]
fn charon_vector_loan_proofs_expand_and_replay() {
    replay_rust_functions(
        "borrowed-vectors",
        BORROWED_VECTORS,
        &[
            "read",
            "write",
            "copy",
            "replace",
            "occupied",
            "take",
            "extract",
            "flag",
            "dual",
            "bypass",
            "snapshot",
            "reborrow",
            "through_helper",
            "shared_then_mut",
            "exchange",
            "held",
            "write_box",
            "overwrite",
            "retain",
            "get_box",
            "through_box",
            "pick",
            "borrow_any",
            "replace_with",
            "replace_slot",
            "store_any",
            "inline_read",
            "update",
            "update_boxed",
            "assign",
            "read_cell",
            "edit_cell",
            "pair",
            "set_flag",
            "replace_word",
            "replace_copy",
            "replace_marker",
            "read_right",
            "write_right",
        ],
    );
}

const VEC_VALUE_SIDECAR: &str = include_str!("../design/charon-trial/vec-values/vecs.click");

// A `Vec<u32>` is the library's `Vec<uint32>`: `Vec::new`, `with_capacity`,
// `push`, `len` and `v[i]` call externs whose contracts state each with the
// library's `vec` functions, a contract reads `v.len()` and `v[i]`, and a
// drop consumes the vector. False claims are refused, including `v[0]` without
// the caller showing the vector is nonempty.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 7.3s in the parallel gate"]
fn charon_vec_values_read_as_the_library_vec() {
    let p = Project::from_fixture("design/charon-trial/vec-values");
    fs::write(p.root.join("borrow.click"), VEC_VALUE_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(VEC_VALUE_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        (
            "    ensures result.len() == 1u64;",
            "    ensures result.len() == 2u64;",
            "fn vec_values::single(x: u32) -> Vec<u32> {\n    ‸ensures result.len() == 2u64;",
        ),
        ("    requires 0u64 < v.len();\n", "", "vec_values::first"),
        (
            "    ensures v.len() == old(v.len()) + 1;",
            "    ensures v.len() == old(v.len()) + 2;",
            "ensures v.len() == old(v.len()) + 2;",
        ),
        (
            "fn vec_values::pushed_len(x: u32) -> usize {\n    ensures result == 1u64;",
            "fn vec_values::pushed_len(x: u32) -> usize {\n    ensures result == 2u64;",
            "ensures result == 2u64;",
        ),
        (
            "fn vec_values::second_of_pair(x: u32, y: u32) -> u32 {\n    ensures result == y;",
            "fn vec_values::second_of_pair(x: u32, y: u32) -> u32 {\n    ensures result == x;",
            "ensures result == x;",
        ),
    ] {
        assert!(VEC_VALUE_SIDECAR.contains(before), "{before}");
        let invalid = VEC_VALUE_SIDECAR.replacen(before, after, 1);
        let function = enclosing_fn(&invalid, expected);
        let error = verify_rust_proof_after(&invalid, &prepared, &format!("fn {function}"))
            .expect_err("a claim the vector program does not meet must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        // A bounded search refusal names the whole contract root, while a
        // direct failed check can name its individual ensures clause.
        assert!(rendered.contains(&function), "{rendered}");
    }
}

// `bump` takes the box out of the vector, writes 7 and pushes it back. Its
// contract keeps the vector's length and pointer and says nothing about what
// the box holds, so `go` returns 7, not the 5 it pushed. `plain` calls only the
// library, and reads its 5. `beside` and `inner` drop a vector and then read
// a slice the caller kept, which needs no proof step. `boxed` does the same
// with a boxed value of a type parameter. `visited` is `go` with the write
// made through `iter_mut`, and returns 7 too.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: verifies a Charon import"]
fn charon_a_call_given_a_vector_may_change_what_its_boxes_hold() {
    let source = include_str!("fixtures/rust-verification/vec-owner-contents/vecs.click");
    let p = Project::from_fixture("tests/fixtures/rust-verification/vec-owner-contents");
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    for function in [
        "fn vb::bump",
        "fn vb::plain",
        "fn vb::beside",
        "fn vb::inner",
        "fn vb::wide",
        "fn vb::array",
        "fn vb::maybe",
        "fn vb::either",
        "fn vb::arm",
        "fn vb::popped",
        "fn vb::boxed",
        "fn vb::poke",
        "fn vb::set",
    ] {
        verify_rust_proof_after(source, &prepared, function)
            .unwrap_or_else(|error| panic!("{function}: {error:?}"));
    }
    for function in ["fn vb::go", "fn vb::visited"] {
        let error = verify_rust_proof_after(source, &prepared, function)
            .expect_err("the boxed value may have changed");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        assert!(format!("{error:?}").contains("5"), "{function}: {error:?}");
    }
}

const STR_VIEWS_SIDECAR: &str = include_str!("fixtures/rust-verification/str-views/strs.click");

// A `&str` is a shared slice of its UTF-8 bytes: `s.len()` and
// `s.is_empty()` call the library's `str::len` and `str::is_empty`, whose
// contracts are reported as assumptions. A claim about a length the calls do
// not give fails.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.2s in the parallel gate"]
fn charon_str_views_read_as_byte_slices() {
    let p = Project::from_fixture("tests/fixtures/rust-verification/str-views");
    fs::write(p.root.join("borrow.click"), STR_VIEWS_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(STR_VIEWS_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        (
            "    ensures result == s.len();",
            "    ensures result == s.len() + 1;",
            "str_views::byte_len",
        ),
        (
            "    ensures result == (s.len() == 0u64);",
            "    ensures result == (s.len() != 0u64);",
            "str_views::blank",
        ),
        (
            "    ensures result == (a.len() > b.len());",
            "    ensures result == (a.len() >= b.len());",
            "str_views::longer",
        ),
    ] {
        assert!(STR_VIEWS_SIDECAR.contains(before), "{before}");
        let invalid = STR_VIEWS_SIDECAR.replacen(before, after, 1);
        let error = verify_rust_proof_after(&invalid, &prepared, &format!("fn {expected}"))
            .expect_err("a claim the string slice program does not meet must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(expected), "{rendered}");
    }
}

const SLICE_RETURNS_SIDECAR: &str =
    include_str!("fixtures/rust-verification/slice-returns/returns.click");

// A function that returns `&[u8]`, `&mut [u8]` or `&str` returns one slice:
// its contract reads `result.len()` and `result.as_ptr()`, a call passes the
// result on, and a caller binds it as one slice local. A
// claim about a length or a data pointer the slice does not have fails.
/// A slice is one value, not its data pointer: comparing a slice with a
/// thin pointer, as `iter.as_slice() == bytes.as_ptr()` or `result.as_ptr()
/// == bytes` did when the slice was its data pointer, is a type error naming
/// `.as_ptr()` (`design/rust-slice-values.md`, "Source compatibility").
#[test]
fn charon_a_slice_compared_with_a_pointer_is_a_type_error() {
    let iterator = Project::from_fixture("design/charon-trial/slice-iter");
    let returns = Project::from_fixture("tests/fixtures/rust-verification/slice-returns");
    for (project, sidecar, before, after) in [
        (
            &iterator,
            SLICE_ITER_PROOF,
            "have loop(0).iter.as_slice().as_ptr() == bytes.as_ptr();",
            "have loop(0).iter.as_slice() == bytes.as_ptr();",
        ),
        (
            &iterator,
            SLICE_ITER_PROOF,
            "invariant iter.as_slice().as_ptr() == bytes.as_ptr() + (bytes.len() - iter.len());",
            "invariant iter.as_slice() == bytes.as_ptr() + (bytes.len() - iter.len());",
        ),
        (
            &returns,
            SLICE_RETURNS_SIDECAR,
            "    ensures result.as_ptr() == bytes.as_ptr();\n}\n\n// A caller",
            "    ensures result == bytes.as_ptr();\n}\n\n// A caller",
        ),
    ] {
        assert!(sidecar.contains(before), "{before}");
        let invalid = sidecar.replace(before, after);
        fs::write(project.root.join("borrow.click"), &invalid).unwrap();
        let prepared = project.prepared().unwrap();
        let error = match ProgramVerificationSession::new_program_prepared(&invalid, &prepared) {
            Ok(_) => panic!("accepted {after}"),
            Err(error) => error.report(),
        };
        assert!(
            error.contains("is a slice, not a pointer") && error.contains("`.as_ptr()`"),
            "{after}: {error}"
        );
    }
}

#[test]
fn charon_slice_returns_are_one_slice() {
    let p = Project::from_fixture("tests/fixtures/rust-verification/slice-returns");
    fs::write(p.root.join("borrow.click"), SLICE_RETURNS_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SLICE_RETURNS_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (function, before, after) in [
        (
            "slice_returns::whole",
            "    ensures result.len() == bytes.len();\n    ensures result.as_ptr() == bytes.as_ptr();\n}\n\n// A call",
            "    ensures result.len() == bytes.len() + 1;\n    ensures result.as_ptr() == bytes.as_ptr();\n}\n\n// A call",
        ),
        (
            "slice_returns::passed",
            "    ensures result.as_ptr() == bytes.as_ptr();\n}\n\n// A caller",
            "    ensures result.as_ptr() == bytes.as_ptr() + 1;\n}\n\n// A caller",
        ),
        (
            "slice_returns::measured",
            "    ensures result == bytes.len();",
            "    ensures result == bytes.len() + 1;",
        ),
        (
            "slice_returns::same",
            "    ensures result[0] == bytes[0];",
            "    ensures result[0] == bytes[0] + 1;",
        ),
        (
            "slice_returns::named",
            "    ensures result.len() == s.len();",
            "    ensures result.len() == s.len() + 1;",
        ),
        (
            "slice_returns::first",
            "fn slice_returns::first(bytes: &[u8]) -> u8 {\n    requires 0u64 < bytes.len();\n    views *bytes;\n    ensures result == bytes[0];\n} by {\n    step_until(function.exit);\n    have at(statement(0).exit, view[0]) == bytes[0];",
            "fn slice_returns::first(bytes: &[u8]) -> u8 {\n    requires 0u64 < bytes.len();\n    views *bytes;\n    ensures result == bytes[0] + 1u8;\n} by {\n    step_until(function.exit);\n    have at(statement(0).exit, view[0]) == bytes[0];",
        ),
        // A proof's read through the returned slice where it was live is the
        // argument's element, and no other value.
        (
            "slice_returns::first",
            "fn slice_returns::first(bytes: &[u8]) -> u8 {\n    requires 0u64 < bytes.len();\n    views *bytes;\n    ensures result == bytes[0];\n} by {\n    step_until(function.exit);\n    have at(statement(0).exit, view[0]) == bytes[0];",
            "fn slice_returns::first(bytes: &[u8]) -> u8 {\n    requires 0u64 < bytes.len();\n    views *bytes;\n    ensures result == bytes[0];\n} by {\n    step_until(function.exit);\n    have at(statement(0).exit, view[0]) == bytes[0] + 1u8;",
        ),
    ] {
        assert!(SLICE_RETURNS_SIDECAR.contains(before), "{before}");
        let invalid = SLICE_RETURNS_SIDECAR.replacen(before, after, 1);
        let error = verify_rust_proof_after(&invalid, &prepared, &format!("fn {function}"))
            .expect_err("a claim the slice result does not meet must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(function), "{rendered}");
        // The slice local a recorded state held spells its data pointer as
        // `view.as_ptr()` and its count as `view.len()`, each read at the
        // point, which lowers; `at(p, view).len()` does not.
        if function == "slice_returns::first" && after.contains("ensures result == bytes[0] + 1u8")
        {
            assert!(
                rendered.contains("at(statement(0).exit, view.as_ptr()) == bytes.as_ptr()"),
                "{rendered}"
            );
            assert!(
                rendered.contains("at(statement(0).exit, view.len()) == bytes.len()"),
                "{rendered}"
            );
        }
    }
}

#[test]
fn charon_str_ranges_check_bounds_and_utf8_boundaries() {
    let sidecar = include_str!("fixtures/rust-verification/str-ranges/ranges.click");
    let p = Project::from_fixture("tests/fixtures/rust-verification/str-ranges");
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: eight string slicing contract mutations"]
fn charon_str_ranges_reject_invalid_cuts() {
    let sidecar = include_str!("fixtures/rust-verification/str-ranges/ranges.click");
    let p = Project::from_fixture("tests/fixtures/rust-verification/str-ranges");
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    for (function, before, after) in [
        (
            "split",
            "utf8::boundary(s.as_ptr(), s.len(), n)",
            "n <= s.len()",
        ),
        ("middle", "i <= j", "j < i"),
        (
            "middle",
            "utf8::boundary(s.as_ptr(), s.len(), j)",
            "j <= s.len()",
        ),
        (
            "left",
            "utf8::boundary(s.as_ptr(), s.len(), i)",
            "s.len() < i",
        ),
        (
            "right",
            "utf8::boundary(s.as_ptr(), s.len(), i)",
            "i <= s.len()",
        ),
        (
            "after",
            "offset < s.len()",
            "offset == 18446744073709551615u64",
        ),
        ("inclusive", "j < s.len()", "j == 18446744073709551615u64"),
        (
            "through",
            "utf8::boundary(s.as_ptr(), s.len(), i + 1u64)",
            "i < s.len()",
        ),
    ] {
        let head = format!("fn ranges::{function}");
        let start = sidecar.find(&head).unwrap();
        let invalid = format!(
            "{}{}",
            &sidecar[..start],
            sidecar[start..].replacen(before, after, 1)
        );
        assert_ne!(invalid, sidecar);
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("a possible string slicing panic must fail verification");
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{error}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: expand and replay an inclusive string index"]
fn charon_str_ranges_expand_inclusive_length_check() {
    let sidecar = include_str!("fixtures/rust-verification/str-ranges/ranges.click");
    let p = Project::from_fixture("tests/fixtures/rust-verification/str-ranges");
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    let site = "requires utf8::boundary(s.as_ptr(), s.len(), i + 1u64);\n    ‸ensures";
    let claim = claims::claim_prepared(sidecar, &prepared, site);
    let expanded =
        click::surface::expand_program_prepared_claim_source_by_label(sidecar, &prepared, &claim)
            .unwrap_or_else(|error| panic!("{}", error.report()));
    assert!(!expanded.contains(" as Str"), "{expanded}");
    let claim = claims::claim_prepared(&expanded, &prepared, site);
    click::surface::without_implicit_solve_for_claim(&claim, || {
        ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
            .map(|_| ())
            .map_err(|error| error.report())
    })
    .unwrap();
}

#[test]
fn charon_str_ranges_refuse_advanced_inclusive_index() {
    let p =
        Project::new("pub fn cut(s: &str) -> &str { let mut r = 0..=0; let _ = r.next(); &s[r] }");
    let error = p.refresh().unwrap_err();
    assert!(
        error.contains("possibly exhausted inclusive range"),
        "{error}"
    );
}

#[test]
fn charon_str_ranges_reject_cut_inside_literal() {
    let p = Project::new(r#"pub fn cut() -> &'static str { let s = "é"; &s[..1] }"#);
    let sidecar = r#"verifying "borrow.rs";
fn cut() -> &str { ensures result.len() == 1u64; }"#;
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let error = verify_rust_proof_after(sidecar, &prepared, "fn cut").unwrap_err();
    assert_eq!(
        error.kind(),
        click::surface::ClickErrorKind::Proof,
        "{error}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: byte classification and refusal checks"]
fn charon_byte_ascii_digit() {
    check_byte_classifier(
        "pub fn digit(b: u8) -> bool { b.is_ascii_digit() }
         pub fn first(data: &[u8]) -> bool { data[0].is_ascii_digit() }",
        r#"import click::bytes;
verifying "borrow.rs";

fn digit(b: u8) -> bool {
    ensures result implies bytes::ascii_digit(b);
    ensures not result implies not bytes::ascii_digit(b);
}

fn first(data: &[u8]) -> bool {
    requires 0u64 < data.len();
    views data[0..data.len()];
    ensures result implies bytes::ascii_digit(data[0]);
    ensures not result implies not bytes::ascii_digit(data[0]);
}"#,
        "digit",
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.6s for byte classification and refusal checks"]
fn charon_byte_ascii_whitespace() {
    check_byte_classifier(
        "pub fn space(b: u8) -> bool { b.is_ascii_whitespace() }
         pub fn first(data: &[u8]) -> bool { data[0].is_ascii_whitespace() }",
        r#"import click::bytes;
verifying "borrow.rs";

fn space(b: u8) -> bool {
    ensures result implies bytes::ascii_whitespace(b);
    ensures not result implies not bytes::ascii_whitespace(b);
}

fn first(data: &[u8]) -> bool {
    requires 0u64 < data.len();
    views data[0..data.len()];
    ensures result implies bytes::ascii_whitespace(data[0]);
    ensures not result implies not bytes::ascii_whitespace(data[0]);
}"#,
        "space",
    );
}

#[cfg(not(feature = "fast-gate"))]
fn check_byte_classifier(source: &str, sidecar: &str, classifier: &str) {
    let p = Project::new(source);
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (name, wrong) in [
        (
            classifier,
            sidecar.replacen("result implies", "result implies not", 1),
        ),
        (
            "first",
            sidecar.replace("    requires 0u64 < data.len();", ""),
        ),
        (
            "first",
            sidecar.replace("views data[0..data.len()]", "views data[0..0u64]"),
        ),
    ] {
        assert_ne!(wrong, sidecar);
        let error = verify_rust_function(&wrong, &prepared, name).unwrap_err();
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{error}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: capture string patterns and reject the inverted comparison"]
fn charon_str_starts_with() {
    let chars = Project::new("pub fn ch(s: &str) -> bool { s.starts_with('x') }");
    let error = chars.refresh().unwrap_err();
    assert!(error.contains("requires a shared &str pattern"), "{error}");

    check_str_pattern(
        r#"pub fn check(s: &str, p: &str) -> bool { s.starts_with(p) }
         pub fn empty(s: &str) -> bool { let p = ""; s.starts_with(p) }
         pub fn unicode() -> bool { let s = "éxyz"; let p = "é"; s.starts_with(p) }"#,
        r#"import click::bytes;
verifying "borrow.rs";

fn check(s: &str, p: &str) -> bool {
    ensures result implies click::rust::str::starts_with(s, p);
    ensures not result implies not click::rust::str::starts_with(s, p);
    ensures result implies p.len() <= s.len();
}

fn empty(s: &str) -> bool {
    ensures result;
} by {
    step_until(statement(1).call(str::starts_with, 0).entry);
    step();
    have bytes::starts_with(s.as_ptr(), s.len(), p.as_ptr(), 0u64) by {
        reveal(bytes::starts_with(s.as_ptr(), s.len(), p.as_ptr(), 0u64));
        reveal(bytes::equal(s.as_ptr(), 0u64, p.as_ptr(), 0u64, 0u64));
        close();
    }
}
fn unicode() -> bool {
    ensures result;
} by {
    step_until(statement(2).call(str::starts_with, 0).entry);
    step();
    have bytes::starts_with(s.as_ptr(), 5u64, p.as_ptr(), 2u64) by {
        reveal(bytes::starts_with(s.as_ptr(), 5u64, p.as_ptr(), 2u64));
        reveal(bytes::equal(s.as_ptr(), 0u64, p.as_ptr(), 0u64, 2u64));
        close();
    }
}"#,
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: capture suffix patterns and reject the inverted comparison"]
fn charon_str_ends_with() {
    check_str_pattern(
        r#"pub fn check(s: &str, p: &str) -> bool { s.ends_with(p) }
         pub fn empty(s: &str) -> bool { let p = ""; s.ends_with(p) }
         pub fn unicode() -> bool { let s = "xyzé"; let p = "é"; s.ends_with(p) }"#,
        r#"import click::bytes;
verifying "borrow.rs";

fn check(s: &str, p: &str) -> bool {
    ensures result implies click::rust::str::ends_with(s, p);
    ensures not result implies not click::rust::str::ends_with(s, p);
    ensures result implies p.len() <= s.len();
}

fn empty(s: &str) -> bool {
    ensures result;
} by {
    step_until(statement(1).call(str::ends_with, 0).entry);
    step();
    have bytes::ends_with(s.as_ptr(), s.len(), p.as_ptr(), 0u64) by {
        reveal(bytes::ends_with(s.as_ptr(), s.len(), p.as_ptr(), 0u64));
        reveal(bytes::equal(s.as_ptr(), s.len() - 0u64, p.as_ptr(), 0u64, 0u64));
        close();
    }
}
fn unicode() -> bool {
    ensures result;
} by {
    step_until(statement(2).call(str::ends_with, 0).entry);
    step();
    have bytes::ends_with(s.as_ptr(), 5u64, p.as_ptr(), 2u64) by {
        reveal(bytes::ends_with(s.as_ptr(), 5u64, p.as_ptr(), 2u64));
        reveal(bytes::equal(s.as_ptr(), 5u64 - 2u64, p.as_ptr(), 0u64, 2u64));
        close();
    }
}"#,
    );
}

#[cfg(not(feature = "fast-gate"))]
fn check_str_pattern(source: &str, sidecar: &str) {
    let p = Project::new(source);
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let wrong = sidecar.replacen("result implies", "result implies not", 1);
    assert_ne!(wrong, sidecar);
    let error = verify_rust_function(&wrong, &prepared, "check").unwrap_err();
    assert_eq!(
        error.kind(),
        click::surface::ClickErrorKind::Proof,
        "{error}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: verify integer parsing and reject unsupported parse targets"]
fn charon_str_parse_u32() {
    let other = Project::new(
        "pub fn wide(s: &str) -> Result<u64, std::num::ParseIntError> { s.parse::<u64>() }",
    );
    let error = other.refresh().unwrap_err();
    assert!(
        error.contains("str::parse requires core FromStr for u32"),
        "{error}"
    );

    let p = Project::new(
        r#"pub fn number(s: &str) -> Result<u32, std::num::ParseIntError> { s.parse::<u32>() }
pub fn fallback(s: &str) -> u32 { match s.parse::<u32>() { Ok(n) => n, Err(_) => 7 } }"#,
    );
    let sidecar = r#"import click::rust::str;
verifying "borrow.rs";
fn number(s: &str) -> Result<u32, ParseIntError> {
    ensures str::valid_u32(s) implies (match result { Result::Ok(n) => true, Result::Err(e) => false });
    ensures str::valid_u32(s) implies (match result { Result::Ok(n) => to_integer(n), Result::Err(e) => 0 }) == str::u32_value(s);
    ensures not str::valid_u32(s) implies (match result { Result::Ok(n) => false, Result::Err(e) => true });
}
fn fallback(s: &str) -> u32 {
    ensures str::valid_u32(s) implies to_integer(result) == str::u32_value(s);
    ensures not str::valid_u32(s) implies result == 7u32;
}"#;
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let wrong = sidecar.replace("result == 7u32", "result == 8u32");
    assert_ne!(wrong, sidecar);
    let error = verify_rust_function(&wrong, &prepared, "fallback").unwrap_err();
    assert_eq!(
        error.kind(),
        click::surface::ClickErrorKind::Proof,
        "{error}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: verify the exact borrowed remainder of strip_prefix"]
fn charon_str_strip_prefix() {
    let p = Project::new(
        r#"pub fn strip<'a>(s: &'a str, p: &str) -> Option<&'a str> { s.strip_prefix(p) }
pub fn rest_len(s: &str, p: &str) -> usize {
    match s.strip_prefix(p) {
        Some(rest) => rest.len(),
        None => 0,
    }
}
pub fn wrap(s: &str) -> Option<&str> { Some(s) }
pub fn empty() -> Option<&'static str> { Some("") }"#,
    );
    let sidecar = r#"import click::rust::str;
import click::rust::slice;
verifying "borrow.rs";

fn strip(s: &str, p: &str) -> Option<&str> {
    ensures result == Option<&str>::None implies not str::starts_with(s, p);
    ensures result != Option<&str>::None implies str::starts_with(s, p);
    ensures p.len() <= s.len() and result != Option<&str>::None implies result == Option<&str>::Some(str::from_utf8_unchecked(slice::subslice(str::as_bytes(s), p.len(), s.len())));
}

fn rest_len(s: &str, p: &str) -> usize {
    ensures p.len() <= s.len() and str::starts_with(s, p) implies result == s.len() - p.len();
    ensures not str::starts_with(s, p) implies result == 0u64;
}
fn wrap(s: &str) -> Option<&str> { ensures result == Option<&str>::Some(s); }
fn empty() -> Option<&str> { ensures result != Option<&str>::None; }"#;
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let wrong = sidecar.replacen("p.len(), s.len()", "0u64, s.len()", 1);
    assert_ne!(wrong, sidecar);
    let error = verify_rust_function(&wrong, &prepared, "strip").unwrap_err();
    assert_eq!(
        error.kind(),
        click::surface::ClickErrorKind::Proof,
        "{error}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: capture trim_ascii and reject a length-preserving contract"]
fn charon_str_trim_ascii() {
    let p = Project::new(
        "pub fn trim(s: &str) -> &str { s.trim_ascii() }
         pub fn size(s: &str) -> usize { s.trim_ascii().len() }",
    );
    let sidecar = r#"import click::rust::str;
import click::utf8;
verifying "borrow.rs";

fn trim(s: &str) -> &str {
    ensures str::trimmed_ascii(s, result);
    ensures result.len() <= s.len();
    ensures utf8::valid(s.as_ptr(), s.len());
}

fn size(s: &str) -> usize {
    ensures result <= s.len();
}"#;
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let wrong = sidecar.replace("result <= s.len()", "result == s.len()");
    assert_ne!(wrong, sidecar);
    let error = verify_rust_function(&wrong, &prepared, "size").unwrap_err();
    assert_eq!(
        error.kind(),
        click::surface::ClickErrorKind::Proof,
        "{error}"
    );
}

#[test]
fn charon_str_ascii_uses_declared_interface() {
    let p = Project::new("pub fn ascii(s: &str) -> bool { s.is_ascii() }");
    let sidecar = r#"import click::utf8;
verifying "borrow.rs";

fn ascii(s: &str) -> bool {
    ensures result implies utf8::ascii(s.as_ptr(), s.len());
    ensures not result implies not utf8::ascii(s.as_ptr(), s.len());
}"#;
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let wrong = sidecar.replacen("result implies", "result implies not", 1);
    let error = verify_rust_function(&wrong, &prepared, "ascii").unwrap_err();
    assert_eq!(
        error.kind(),
        click::surface::ClickErrorKind::Proof,
        "{error}"
    );
}

#[test]
fn charon_str_boundaries_use_utf8_byte_offsets() {
    let sidecar = include_str!("fixtures/rust-verification/str-boundary/checks.click");
    let p = Project::from_fixture("tests/fixtures/rust-verification/str-boundary");
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (function, expected, wrong) in [
        ("interior", "ensures not result;", "ensures result;"),
        ("end", "ensures result;", "ensures not result;"),
        ("past", "ensures not result;", "ensures result;"),
    ] {
        let head = format!("fn checks::{function}");
        let start = sidecar.find(&head).unwrap();
        let invalid = format!(
            "{}{}",
            &sidecar[..start],
            sidecar[start..].replacen(expected, wrong, 1)
        );
        assert_ne!(invalid, sidecar);
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("the opposite boundary result must fail");
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{error}"
        );
    }
}

#[test]
fn charon_str_comparisons_use_contents_without_implying_identity() {
    let sidecar = include_str!("fixtures/rust-verification/str-equality/eq.click");
    let p = Project::from_fixture("tests/fixtures/rust-verification/str-equality");
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (function, before, after) in [
        (
            "same",
            "ensures result implies click::rust::str::equal(a, b)",
            "ensures result implies a == b",
        ),
        (
            "different",
            "ensures result implies not click::rust::str::equal(a, b)",
            "ensures result implies click::rust::str::equal(a, b)",
        ),
    ] {
        assert!(sidecar.contains(before));
        let invalid = sidecar.replacen(before, after, 1);
        let error = verify_rust_proof_after(&invalid, &prepared, &format!("fn eq::{function}"))
            .expect_err("a string comparison only states content equality or inequality");
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{error}"
        );
    }
}

#[test]
fn charon_str_literals_use_exact_utf8_storage() {
    let sidecar = include_str!("fixtures/rust-verification/str-literals/literals.click");
    let p = Project::from_fixture("tests/fixtures/rust-verification/str-literals");
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (function, before, after) in [
        ("text", "[4] == 33u8", "[5] == 0u8"),
        ("size", "result == 5u64", "result == 4u64"),
        ("byte", "result == 169u8", "result == 0u8"),
        ("empty", "result.len() == 0u64", "result.len() == 1u64"),
    ] {
        assert!(sidecar.contains(before));
        let invalid = sidecar.replacen(before, after, 1);
        let error =
            verify_rust_proof_after(&invalid, &prepared, &format!("fn literals::{function}"))
                .expect_err("a literal has exactly its UTF-8 bytes");
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{error}"
        );
    }
}

const STR_BYTES_SIDECAR: &str = include_str!("fixtures/rust-verification/str-bytes/bytes.click");

// `s.as_bytes()` calls the library's `str::as_bytes`, whose contract gives
// the string's bytes as one byte slice with the same data pointer and
// length: the code reads its length, and indexes it in bounds. A claim
// about a length the view does not have fails, and so does an index into
// a string that may be empty.
#[test]
fn charon_str_as_bytes_reads_the_same_bytes() {
    let p = Project::from_fixture("tests/fixtures/rust-verification/str-bytes");
    fs::write(p.root.join("borrow.click"), STR_BYTES_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(STR_BYTES_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (function, before, after) in [
        (
            "str_bytes::byte_count",
            "    ensures result == s.len();",
            "    ensures result == s.len() + 1;",
        ),
        (
            "str_bytes::first_byte",
            "    requires 0u64 < s.len();\n",
            "",
        ),
        (
            "str_bytes::first_byte",
            "    ensures result == click::rust::str::as_bytes(s)[0];",
            "    ensures result == click::rust::str::as_bytes(s)[0] + 1u8;",
        ),
    ] {
        assert!(STR_BYTES_SIDECAR.contains(before), "{before}");
        let invalid = STR_BYTES_SIDECAR.replacen(before, after, 1);
        let error = verify_rust_proof_after(&invalid, &prepared, &format!("fn {function}"))
            .expect_err("a claim the byte view does not meet must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(function), "{rendered}");
        // The refused index's condition counts the stored slice local by
        // its own name, a spelling that lowers, not through its data
        // pointer (`bytes.as_ptr().len()`).
        if after.is_empty() {
            assert!(
                rendered.contains("could not show `0u64 < bytes.len()`"),
                "{rendered}"
            );
            assert!(!rendered.contains("as_ptr().len()"), "{rendered}");
        }
    }
}

const CALL_SLICE_METHODS_SIDECAR: &str =
    include_str!("fixtures/rust-verification/call-slice-methods/methods.click");

// A method called directly on a call's slice result, `whole(bytes).len()`
// and `s.as_bytes().len()`: rustc keeps the result in a compiler local the
// source does not name, which holds it as one slice. A claim the length
// does not meet fails, and its goal spells the length through the call's
// result, `<call>.result.len()`, not through the callee's contract.
#[test]
fn charon_methods_on_a_call_slice_result_read_the_result() {
    let p = Project::from_fixture("tests/fixtures/rust-verification/call-slice-methods");
    fs::write(p.root.join("borrow.click"), CALL_SLICE_METHODS_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(CALL_SLICE_METHODS_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (function, before, after, call) in [
        (
            "call_slice_methods::whole_len",
            "    ensures result == bytes.len();",
            "    ensures result == bytes.len() + 1;",
            "statement(0).call(call_slice_methods::whole, 0).result).len()",
        ),
        (
            "call_slice_methods::byte_count",
            "    ensures result == s.len();",
            "    ensures result == s.len() + 1;",
            "statement(0).call(str::as_bytes, 0).result).len()",
        ),
    ] {
        assert!(CALL_SLICE_METHODS_SIDECAR.contains(before), "{before}");
        let invalid = CALL_SLICE_METHODS_SIDECAR.replacen(before, after, 1);
        let error = verify_rust_proof_after(&invalid, &prepared, &format!("fn {function}"))
            .expect_err("a claim the call's slice result does not meet must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(function), "{rendered}");
        assert!(rendered.contains(call), "{rendered}");
        assert!(!rendered.contains("<temporary storage>"), "{rendered}");
    }
}

const OPTION_TAKE_SIDECAR: &str = include_str!("../design/charon-trial/option-take/take.click");

// `o.take()` moves the option out and leaves `None`, for an option of a box,
// of a scalar, and through a reference: a claim that the option kept its
// value, or that the result lost it, fails.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4.2s in the parallel gate"]
fn charon_option_take_moves_out_and_leaves_none() {
    let p = Project::from_fixture("design/charon-trial/option-take");
    fs::write(p.root.join("borrow.click"), OPTION_TAKE_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    let taken = prepared
        .export()
        .functions
        .iter()
        .find(|function| {
            click::languages::rust::names::rust_display_name(&function.name).as_deref()
                == Some("option_take::taken")
        })
        .expect("option_take::taken in the Rust import");
    click::surface::with_proof_trace(&taken.name, || {
        ProgramVerificationSession::new_program_prepared(OPTION_TAKE_SIDECAR, &prepared)
            .unwrap_or_else(|error| panic!("{error:?}"));
        let trace = click::surface::accepted_proof_trace(
            &|_, _| None,
            &|_, _, _| None,
            &|_, _, _| false,
            None,
        )
        .expect("accepted option_take::taken proof trace");
        assert!(!trace.contains("__rust_mir_"), "{trace}");
    });
    // `o: &mut Option<u32>` owns `*o` with no clause written.
    let derived = OPTION_TAKE_SIDECAR.replacen("    owns *o;\n", "", 1);
    assert_ne!(derived, OPTION_TAKE_SIDECAR);
    ProgramVerificationSession::new_program_prepared(&derived, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        (
            "fn option_take::taken(x: u32) -> u32 {\n    ensures result == x;",
            "fn option_take::taken(x: u32) -> u32 {\n    ensures result == x + 1u32;",
            "ensures result == x + 1u32;",
        ),
        (
            "fn option_take::taken_twice(x: u32) -> u32 {\n    ensures result == x;",
            "fn option_take::taken_twice(x: u32) -> u32 {\n    ensures result == 1u32;",
            "ensures result == 1u32;",
        ),
        (
            "fn option_take::scalar_taken(x: u32) -> u32 {\n    ensures result == x;",
            "fn option_take::scalar_taken(x: u32) -> u32 {\n    ensures result == 0u32;",
            "ensures result == 0u32;",
        ),
        (
            "    ensures *o == Option<u32>::None;",
            "    ensures *o == old(*o);",
            "ensures *o == old(*o);",
        ),
    ] {
        assert!(OPTION_TAKE_SIDECAR.contains(before), "{before}");
        let invalid = OPTION_TAKE_SIDECAR.replacen(before, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim the take program does not meet must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = claims::named_in_failure(&invalid, &prepared, expected);
        assert!(rendered.contains(&expected), "{rendered}");
    }
}

const BOX_FIELD_SIDECAR: &str = include_str!("../design/charon-trial/box-fields/holder.click");

// Owning an `Option<Box<Cell>>` field grants its type resource. Match
// before unfolding to expose the active arm's resources for drop.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3.0s in the parallel gate"]
fn charon_box_fields_take_and_assign_through_self() {
    let p = Project::from_fixture("design/charon-trial/box-fields");
    fs::write(p.root.join("borrow.click"), BOX_FIELD_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(BOX_FIELD_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        (
            "ensures result == old(match self.slot { Option::Some(b) => b.value, Option::None => 0u32 });",
            "ensures result == 0u32;",
            "ensures result == 0u32;",
        ),
        (
            "ensures self.slot == Option<Box<box_fields::Cell>>::None;",
            "ensures self.slot == old(self.slot);",
            "ensures self.slot == old(self.slot);",
        ),
        (
            "ensures (match self.slot { Option::Some(b) => b.value, Option::None => 0u32 }) == x;",
            "ensures (match self.slot { Option::Some(b) => b.value, Option::None => 0u32 }) == 0u32;",
            "ensures (match self.slot { Option::Some(b) => b.value, Option::None => 0u32 }) == 0u32;",
        ),
        (
            "    fn read(&mut self) -> u32 {\n        owns self.slot;\n",
            "    fn read(&mut self) -> u32 {\n",
            "message: missing resource fact `owns Option<Box<box_fields::Cell>>(old(*self))`",
        ),
    ] {
        assert!(BOX_FIELD_SIDECAR.contains(before), "{before}");
        let invalid = BOX_FIELD_SIDECAR.replacen(before, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim the box-field program does not meet must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = match expected.strip_prefix("message: ") {
            Some(text) => text.to_string(),
            None => claims::named_in_failure(&invalid, &prepared, expected),
        };
        assert!(rendered.contains(&expected), "{rendered}");
    }
}

// A proof names a call of a library function as a diagnostic prints it,
// `call(Box::new<box_fields::Cell>, 0)`, type arguments included, with or
// without a turbofish. The path alone names no call; its refusal lists the
// instances the function calls, spelled as a selector writes them.
// `rust_syntax::call_selector_tests` keeps the spelling in the gate.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.3s focused"]
fn charon_a_library_call_is_selected_as_a_diagnostic_prints_it() {
    let p = Project::from_fixture("design/charon-trial/box-fields");
    fs::write(p.root.join("borrow.click"), BOX_FIELD_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    // `put`'s own proof, stepping to the selected call before the exit.
    let put = BOX_FIELD_SIDECAR
        .find("fn put(")
        .expect("put in holder.click");
    let proof = |selector: &str| {
        format!(
            "{}{}",
            &BOX_FIELD_SIDECAR[..put],
            BOX_FIELD_SIDECAR[put..].replace(
                "step_until(function.exit);",
                &format!("step_until(call({selector}).entry); step_until(function.exit);"),
            )
        )
    };
    for selector in [
        "Box::new<box_fields::Cell>, 0",
        "Box::new::<box_fields::Cell>, 0",
    ] {
        verify_rust_proof_after(&proof(selector), &prepared, "fn put(")
            .unwrap_or_else(|error| panic!("{selector}: {error:?}"));
    }
    for (selector, expected) in [
        (
            "Box::new<box_fields::Cell>, 1",
            "calls `Box::new<box_fields::Cell>` 1 time(s)",
        ),
        (
            "Box::drop, 0",
            "calls `Box::drop` 0 time(s), so it has no `call(Box::drop, 0)`; it calls \
             `Box::drop<box_fields::Cell>`: a generic function's call is named with its type \
             arguments, `call(Box::drop<box_fields::Cell>, 0)`",
        ),
    ] {
        let error = verify_rust_proof_after(&proof(selector), &prepared, "fn put(")
            .expect_err("a call the function does not make is refused");
        let rendered =
            click::languages::rust::names::display_rust_names(&format!("{error}")).into_owned();
        assert!(rendered.contains(expected), "{selector}: {rendered}");
    }
}

const RECURSIVE_DROP_SIDECAR: &str =
    include_str!("../design/charon-trial/recursive-drop/list.click");

/// The recursive-drop fixture, imported.
fn recursive_drop_prepared() -> click::languages::rust::PreparedRustImport {
    let p = Project::from_fixture("design/charon-trial/recursive-drop");
    fs::write(p.root.join("borrow.click"), RECURSIVE_DROP_SIDECAR).unwrap();
    p.prepared().unwrap()
}

/// Verifies the recursive-drop fixture with `before` replaced by `after` and
/// checks the refusal names `expected`.
fn assert_recursive_drop_refused(
    prepared: &click::languages::rust::PreparedRustImport,
    before: &str,
    after: &str,
    expected: &str,
) {
    assert!(RECURSIVE_DROP_SIDECAR.contains(before), "{before}");
    let invalid = RECURSIVE_DROP_SIDECAR.replacen(before, after, 1);
    let error = ProgramVerificationSession::new_program_prepared(&invalid, prepared)
        .err()
        .expect("a claim the recursive-drop program does not meet must fail");
    let rendered = format!("{error:?} {error}");
    let rendered = click::languages::rust::names::display_rust_names(&rendered);
    assert!(rendered.contains(expected), "{rendered}");
}

/// A box of a struct holding a box is dropped through the compiler's drop
/// glue, a recursive function checked against `impl Destruct`'s
/// `drop_glue` contract: assigning `None` to a list's head frees every node,
/// and a stack local returned by `Stack::new()` hands the list `push`
/// produced to its glue at scope end. `pop`'s `self.head.take()?` returns
/// `None` from an empty stack and otherwise frees the head node, whose
/// fields it moved out, so `round_trip` returns what it pushed.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3.3s in the parallel gate"]
fn charon_recursive_drop_frees_every_node() {
    let prepared = recursive_drop_prepared();
    let (session, _) =
        ProgramVerificationSession::new_program_prepared(RECURSIVE_DROP_SIDECAR, &prepared)
            .unwrap_or_else(|error| panic!("{error:?}"));
    // The returned stack's list is the one its struct holds: a proof that
    // folds another is refused, checked alone in the retained session.
    let invalid = RECURSIVE_DROP_SIDECAR.replacen(
        "values: List<u32>::Nil,",
        "values: List::Cons(0u32, List<u32>::Nil),",
        1,
    );
    assert_ne!(invalid, RECURSIVE_DROP_SIDECAR);
    let proof = invalid.find("fn new(").unwrap();
    let proof = proof + invalid[proof..].find("} by {").unwrap() + "} by {".len();
    let offset = proof + invalid[proof..].find(|c: char| !c.is_whitespace()).unwrap();
    let line = invalid[..offset].matches('\n').count() + 1;
    let column = invalid[..offset].rsplit('\n').next().unwrap().len() + 1;
    let error = session
        .verify_at_prepared(&invalid, line, column)
        .expect_err("a stack built empty must not fold a nonempty list");
    let rendered = format!("{error:?} {error}");
    let rendered = click::languages::rust::names::display_rust_names(&rendered);
    assert!(
        rendered.contains("recursive_drop::Stack::new"),
        "{rendered}"
    );
}

/// The glue frees each node, which only an owned allocation allows, and its
/// recursion is ranked by the list it consumes.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3.5s in the parallel gate"]
fn charon_recursive_drop_glue_needs_ownership_and_a_measure() {
    let prepared = recursive_drop_prepared();
    assert_recursive_drop_refused(
        &prepared,
        "            owns allocation(p, sizeof(recursive_drop::Node));\n",
        "",
        "missing resource fact `owns allocation(<pointer A>, 16)`",
    );
    assert_recursive_drop_refused(
        &prepared,
        "        decreases rest;\n",
        "",
        "is ranked by no function-level `decreases` measure",
    );
}

/// `push`, `pop` and `round_trip` refuse claims the stack does not meet.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.8s in the parallel gate"]
fn charon_stack_refuses_false_push_pop_and_round_trip_claims() {
    let prepared = recursive_drop_prepared();
    for (head, before, after, expected) in [
        (
            "fn push(",
            "ensures after.values == List::Cons(value, old(before.values));",
            "ensures after.values == old(before.values);",
            "recursive_drop::Stack::push",
        ),
        (
            "fn pop(",
            "ensures result == first(old(before.values));",
            "ensures result == Option<u32>::None;",
            "recursive_drop::Stack::pop",
        ),
        (
            "fn recursive_drop::round_trip(",
            "ensures result == Option<u32>::Some(x);",
            "ensures result == Option<u32>::None;",
            "recursive_drop::round_trip",
        ),
    ] {
        assert!(RECURSIVE_DROP_SIDECAR.contains(before), "{before}");
        let invalid = RECURSIVE_DROP_SIDECAR.replacen(before, after, 1);
        // The separate positive test covers the complete recursive-drop fixture.
        let error = verify_rust_proof_after(&invalid, &prepared, head)
            .expect_err("the mutated stack claim must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(expected), "{rendered}");
    }
}

const GENERIC_STACK_SIDECAR: &str =
    include_str!("../design/charon-trial/generic-stack/stack.click");

/// The generic-stack program, imported unchanged.
fn generic_stack_prepared() -> click::languages::rust::PreparedRustImport {
    let p = Project::from_fixture("design/charon-trial/generic-stack");
    fs::write(p.root.join("borrow.click"), GENERIC_STACK_SIDECAR).unwrap();
    p.prepared().unwrap()
}

/// `Stack<T>`'s `new`, `push`, `pop` and `size`, and the drop glue of
/// `Node<T>` and `Stack<T>`, are verified once for every `T`, over a
/// `nodes<T>` resource holding a `List<T>`. `round_trip` pops the element
/// at `u32` and `drop_singleton` leaves an abstract `T` to be dropped.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 6.2s in the parallel gate"]
fn charon_generic_stack_verifies_once_for_every_type() {
    let prepared = generic_stack_prepared();
    let function_labels: Vec<_> = prepared
        .export()
        .functions
        .iter()
        .map(|function| click::languages::rust::names::display_rust_names(&function.name))
        .collect();
    for label in [
        "<generic_stack::Node<T> as Destruct>::drop_glue",
        "<generic_stack::Stack<u32> as Destruct>::drop_glue",
    ] {
        assert!(
            function_labels.iter().any(|name| name == label),
            "{function_labels:?}"
        );
    }
    ProgramVerificationSession::new_program_prepared(GENERIC_STACK_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));

    // The compiler's recursive glue must actually call mem::drop<T>
    // on the node's value. Both its resource and its guard are needed.
    // A pop moves the same resource out of the node instead.
    for (method, clause, expected) in [
        (
            "fn drop_glue(",
            "requires Destruct::ready<T>(self.value);",
            "precondition clause 2 of `mem::drop<T>`",
        ),
        (
            "fn drop_glue(",
            "consumes T(self.value);",
            "missing resource fact `owns T(",
        ),
        ("fn pop(", "owns T(p.value);", "missing resource fact `T("),
    ] {
        let invalid = GENERIC_STACK_SIDECAR.replacen(clause, "", 1);
        assert_ne!(invalid, GENERIC_STACK_SIDECAR);
        let error = verify_rust_proof_after(&invalid, &prepared, method)
            .expect_err("each element needs its own transfer or destruction");
        let report = error.report();
        let report = click::languages::rust::names::display_rust_names(&report);
        assert!(report.contains(expected), "{clause}: {report}");
    }

    // Without the element's guard and its proof, the push still goes
    // through. The first unmet obligation is at the stack's scope exit.
    let mut pending =
        GENERIC_STACK_SIDECAR.replacen("requires Destruct::ready<T>(x);", "ensures true;", 1);
    let proof = pending
        .find("    have forall (y: T) { listed(pushed.values, y)")
        .unwrap();
    let step = pending[proof..]
        .find("    step_until(function.exit);")
        .unwrap();
    pending.replace_range(proof..proof + step, "");
    let error = verify_rust_proof_after(&pending, &prepared, "fn generic_stack::drop_singleton")
        .expect_err("the nonempty stack requires readiness");
    let report = error.report();
    let report = click::languages::rust::names::display_rust_names(&report);
    assert!(
        report.contains(
            "precondition clause 4 of `<generic_stack::Stack<T> as Destruct>::drop_glue`"
        ),
        "{report}"
    );
}

/// A Rust function's statements as written name its points, as a C
/// function's do: `round_trip`'s three statements each make one call, which
/// its proof reaches by `statement(i).call(0)`, and a statement the function
/// does not have is refused.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.9s in the parallel gate"]
fn charon_rust_statements_as_written_name_their_calls() {
    let prepared = generic_stack_prepared();
    let proof = "    step_until(statement(2).call(0).entry);";
    assert!(GENERIC_STACK_SIDECAR.contains(proof), "{proof}");
    verify_rust_function(
        GENERIC_STACK_SIDECAR,
        &prepared,
        "generic_stack::round_trip",
    )
    .unwrap_or_else(|error| panic!("{error:?}"));
    // `round_trip` has three statements.
    let missing =
        GENERIC_STACK_SIDECAR.replacen(proof, "    step_until(statement(3).call(0).entry);", 1);
    let error = verify_rust_function(&missing, &prepared, "generic_stack::round_trip")
        .expect_err("a statement the function does not have is refused");
    assert!(
        format!("{error}").contains("has no `statement(3)`"),
        "{error}"
    );
}

/// A `push` that claims the old list is kept is refused.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.5s in the parallel gate"]
fn charon_generic_stack_refuses_a_push_that_keeps_the_old_list() {
    let prepared = generic_stack_prepared();
    let before = "ensures after.values == List::Cons(value, old(before.values));";
    assert!(GENERIC_STACK_SIDECAR.contains(before));
    let invalid =
        GENERIC_STACK_SIDECAR.replacen(before, "ensures after.values == old(before.values);", 1);
    let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
        .err()
        .expect("a push that keeps the old list must fail");
    let rendered = format!("{error:?} {error}");
    let rendered = click::languages::rust::names::display_rust_names(&rendered);
    assert!(
        rendered.contains("generic_stack::Stack<T>::push"),
        "{rendered}"
    );
}

const GENERIC_CONTAINER_SIDECAR: &str =
    include_str!("../design/charon-trial/generic-container/container.click");

/// The generic-container program, imported unchanged.
fn generic_container_prepared() -> click::languages::rust::PreparedRustImport {
    let p = Project::from_fixture("design/charon-trial/generic-container");
    fs::write(p.root.join("borrow.click"), GENERIC_CONTAINER_SIDECAR).unwrap();
    p.prepared().unwrap()
}

/// `impl<T> Container<T> for Stack<T>` defines the object's `items` from the
/// `nodes<T>` resource it holds and refines the interface's `Integer`
/// clauses once for every `T`; `round_trip_dyn` proves through `&mut dyn
/// Container<u32>`, naming `items(container)` in its proof.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: whole generic-container verification takes 17.9s locally and exceeded the gate's 30s CI limit"]
fn charon_generic_container_verifies_through_a_dyn_container() {
    let prepared = generic_container_prepared();
    // Reuse size's verified contract when count passes it the resource
    // indexed by the optional head of the list.
    verify_and_replay_rust_contract(
        GENERIC_CONTAINER_SIDECAR,
        &prepared,
        "fn count(&self) -> usize {\n    } ‸by {",
    );
}

/// The stack's `put` requiring more of the list's length than the
/// interface's `Integer` clauses give is refused as no refinement, and a
/// caller claiming the container lost its list is refused.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3.6s in the parallel gate"]
fn charon_generic_container_refuses_a_stronger_put_and_a_false_caller() {
    let prepared = generic_container_prepared();
    // The interface passes ownership of the value to the implementation.
    // Removing it leaves the implementation unable to call push.
    let missing = GENERIC_CONTAINER_SIDECAR.replacen("consumes T(value);", "", 1);
    let error = verify_rust_proof_after(
        &missing,
        &prepared,
        "function size(self) -> usize { self.len }\n    fn put(",
    )
    .expect_err("put needs the value's type resource");
    assert!(
        error
            .report()
            .contains("missing resource fact `owns T(value)`"),
        "{error}"
    );

    for (before, after, expected) in [
        (
            "produces Option<T>(result);",
            "produces T(result);",
            "the type resources of its by-value arguments and result",
        ),
        (
            "    fn put(&mut self, value: T) {\n    }\n    fn take",
            "    fn put(&mut self, value: T) {\n        requires length(state.values) == 0;\n    }\n    fn take",
            "does not refine the trait method interface",
        ),
        (
            "ensures items(container) == old(items(container));",
            "ensures items(container) == List<u32>::Nil;",
            "round_trip_dyn",
        ),
    ] {
        assert!(GENERIC_CONTAINER_SIDECAR.contains(before), "{before}");
        let invalid = GENERIC_CONTAINER_SIDECAR.replacen(before, after, 1);
        // The positive test checks every implementation body. Here the
        // interface-refinement check and the mutated caller are the targets;
        // do not replay the unrelated stack transport proofs for each case.
        let error = verify_rust_function(&invalid, &prepared, "generic_container::round_trip_dyn")
            .err()
            .unwrap_or_else(|| panic!("`{after}` must fail"));
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        assert!(rendered.contains(expected), "{rendered}");
    }
}

/// A resource fact reading a `usize` field of a generic struct's instance,
/// `owns p.len; fact p.len == size;` on a `Pair<u32>`, is covered by the
/// field's segment, which counts eight-byte elements.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.4s in the parallel gate"]
fn charon_resource_fact_reads_a_usize_field_of_a_generic_instance() {
    let p = Project::isolated(
        "pub struct Pair<T> { pub value: T, pub len: usize }\npub fn pair_len(p: &Pair<u32>) -> usize { p.len }\n",
    );
    fs::write(
        p.project_file(),
        r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}},
            "crate": {"name": "borrow", "edition": "2021", "features": [],
                "roots": ["borrow::pair_len"], "files": ["borrow.rs"]}}}}"#,
    )
    .unwrap();
    let sidecar = "verifying \"borrow.rs\";\n\nresource sized(p: *mut borrow::Pair<u32>) {\n    field size: usize;\n    owns p.len;\n    fact p.len == size;\n}\n\nfn borrow::pair_len(p: &borrow::Pair<u32>) -> usize {\n    views p.len;\n    ensures result == p.len;\n}\n";
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
}

/// A generic function is verified once, and `p + 1` moves by `size_of::<T>()`,
/// which its contract does not know. Taking `T` as 8 bytes would prove 8 for
/// the `u32` of `caller`, whose own step is 4.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: runs the Rust exporter"]
fn charon_a_generic_contract_cannot_step_over_its_type_parameter() {
    let p = Project::isolated(
        "pub fn unit<T>(p: &T) -> i32 { 1 }
pub fn caller(p: &u32) -> i32 { unit(p) }
",
    );
    fs::write(
        p.project_file(),
        r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}},
            "crate": {"name": "borrow", "edition": "2021", "features": [],
                "roots": ["borrow::caller"], "files": ["borrow.rs"]}}}}"#,
    )
    .unwrap();
    let sidecar = r#"verifying "borrow.rs";
fn borrow::unit<T>(p: &T) -> i32 { views *p; ensures result == 1; }
fn borrow::caller(p: &u32) -> i32 { views *p; ensures address(p + 1) == address(p) + 4u64; }
"#;
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let stepping = sidecar
        .replace("result == 1", "address(p + 1) == address(p) + 8u64")
        .replace("4u64", "8u64");
    let error = ProgramVerificationSession::new_program_prepared(&stepping, &prepared)
        .err()
        .expect("a step over `T` must be refused");
    assert!(error.message().contains("no known step"), "{error:?}");
}

/// Click names a library type without knowing its size: `Option<u8>` takes 2
/// bytes and `Vec<u8>` 24, so neither pointer steps by the model's 8. A
/// reference to one is still viewed whole, and `u64` still steps by 8.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: runs the Rust exporter"]
fn charon_a_pointer_to_a_library_type_has_no_known_step() {
    for (pointee, known) in [("Option<u8>", false), ("Vec<u8>", false), ("u64", true)] {
        let p = Project::isolated(&format!("pub fn t(p: &{pointee}) -> i32 {{ 1 }}\n"));
        fs::write(
            p.project_file(),
            r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}},
                "crate": {"name": "borrow", "edition": "2021", "features": [],
                    "roots": ["borrow::t"], "files": ["borrow.rs"]}}}}"#,
        )
        .unwrap();
        let sidecar = format!(
            "verifying \"borrow.rs\";\nfn borrow::t(p: &{pointee}) -> i32 {{ views *p; ensures *p == old(*p); }}\n"
        );
        fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
            .unwrap_or_else(|error| panic!("{pointee}: {error:?}"));
        let stepping = sidecar.replace("*p == old(*p)", "address(p + 1) == address(p) + 8u64");
        let result = ProgramVerificationSession::new_program_prepared(&stepping, &prepared);
        if known {
            result.unwrap_or_else(|error| panic!("{pointee}: {error:?}"));
        } else {
            let error = result
                .err()
                .expect("a step of unknown size must be refused");
            assert!(error.message().contains("no known step"), "{error:?}");
        }
    }
}

/// A generic struct's size is a term, not a number of bytes. A call may
/// return one straight into its caller's result, and a loop may write one
/// that is a local. The false claim beside each true one is refused.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: runs the Rust exporter"]
fn charon_generic_structs_pass_through_calls_and_loops() {
    let p = Project::isolated(
        "pub struct W<T> { pub v: T, pub n: u32 }
pub fn id<T>(w: W<T>) -> W<T> { w }
pub fn dis<T>(w: W<T>) { let _ = w; }
pub fn written<T>(a: W<T>) -> W<T> { let mut c = a; c.n = 7; id(c) }
pub fn second<T, U>(a: W<T>, b: W<U>) -> W<U> { dis(a); id(b) }
pub fn looped<T: Copy>(a: W<T>, k: u32) -> u32 { let mut c = a; let mut i = 0; while i < k { c.n = 7; i += 1; } c.n = 8; c.n }
",
    );
    fs::write(
        p.project_file(),
        r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}},
            "crate": {"name": "borrow", "edition": "2021", "features": [],
                "roots": ["borrow::id", "borrow::dis", "borrow::written", "borrow::second", "borrow::looped"],
                "files": ["borrow.rs"]}}}}"#,
    )
    .unwrap();
    let sidecar = r#"verifying "borrow.rs";
fn borrow::id<T>(w: borrow::W<T>) -> borrow::W<T> { ensures result.n == w.n; ensures result.v == w.v; }
fn borrow::dis<T>(w: borrow::W<T>) { }
fn borrow::written<T>(a: borrow::W<T>) -> borrow::W<T> { ensures result.n == 7u32; }
fn borrow::second<T, U>(a: borrow::W<T>, b: borrow::W<U>) -> borrow::W<U> { ensures result.n == old(b.n); }
fn borrow::looped<T: Copy>(a: borrow::W<T>, k: u32) -> u32 { ensures result == 8u32; } by {
    step_until(loop(0).entry);
    loop { decreases k - i; invariant i <= k; }
}
"#;
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (truth, lie, function) in [
        (
            "result.n == 7u32",
            "result.n == 9u32",
            "fn borrow::written<",
        ),
        (
            "result.n == old(b.n)",
            "result.n == 9u32",
            "fn borrow::second<",
        ),
        ("result == 8u32", "result == 7u32", "fn borrow::looped<"),
    ] {
        assert_eq!(sidecar.matches(truth).count(), 1, "{truth}");
        let error = verify_rust_proof_after(&sidecar.replace(truth, lie), &prepared, function)
            .err()
            .unwrap_or_else(|| panic!("`{lie}` must fail in {function}"));
        assert!(
            error.message().contains("unclosed goal"),
            "{function}: {}",
            error.message()
        );
    }
}

/// Dropping a struct local holding a box runs its drop glue, which takes the
/// list its contract consumes from the caller; a caller that never received
/// one cannot drop the struct.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.5s in the parallel gate"]
fn charon_struct_local_drop_needs_the_resource_its_glue_consumes() {
    let p = Project::new(
        "pub struct Node { value: u32, next: Option<Box<Node>> }\npub struct Stack { head: Option<Box<Node>> }\npub fn made(x: u32) -> u32 { let _s = Stack { head: None }; x }\n",
    );
    // The fixture's resource and glue contracts, at this crate's names.
    let fixture = RECURSIVE_DROP_SIDECAR
        .replace("verifying \"list.rs\";", "verifying \"borrow.rs\";")
        .replace("recursive_drop::", "");
    let methods = fixture.find("impl Stack {").unwrap();
    let stack_glue = fixture.find("// A stack's drop drops its head.").unwrap();
    let pushed = fixture.find("// The stack local is dropped").unwrap();
    let sidecar = format!(
        "{}{}fn made(x: u32) -> u32 {{\n    ensures result == x;\n}}\n",
        &fixture[..methods],
        &fixture[stack_glue..pushed],
    );
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let error = ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
        .err()
        .expect("a stack local's drop without its list must fail");
    let rendered = format!("{error:?} {error}");
    assert!(
        rendered.contains("has an unbound instance binder `rest`"),
        "{rendered}"
    );
}

const GENERIC_ALIGNMENT_SIDECAR: &str =
    include_str!("../design/charon-trial/generic-alignment/align.click");

// An abstract type's alignment is its `alignof(T)` term: a generic function
// requiring `aligned(value, alignof(T))` is verified once, each caller proves
// the alignment at its own type, and a generic claim that the alignment is
// one number is refused.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust generic alignment fixture"]
fn charon_generic_alignment_is_each_instances_own() {
    let p = Project::from_fixture("design/charon-trial/generic-alignment");
    fs::write(p.root.join("borrow.click"), GENERIC_ALIGNMENT_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(GENERIC_ALIGNMENT_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for claim in [
        "    ensures alignof(T) == 4u64;",
        "    ensures aligned(value, 4);",
    ] {
        let invalid = GENERIC_ALIGNMENT_SIDECAR.replacen(
            "    ensures result == *value;\n",
            &format!("    ensures result == *value;\n{claim}\n"),
            1,
        );
        assert_ne!(invalid, GENERIC_ALIGNMENT_SIDECAR);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim that an abstract alignment is one number must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let named = claims::named_in_failure(&invalid, &prepared, claim.trim_start());
        assert!(rendered.contains(&named), "{claim}: {rendered}");
    }
}

const SCALAR_BOX_SIDECAR: &str = include_str!("../design/charon-trial/scalar-boxes/scalar.click");

// A box of a scalar is the address of its value: made, read, written,
// passed and returned by value, held in an option, lent by reference, and
// freed. `lent` is verified after `make`'s `Box<u64>`, whose access width at
// a recurring address once leaked into it.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust scalar box fixture"]
fn charon_scalar_boxes_hold_their_value() {
    let p = Project::from_fixture("design/charon-trial/scalar-boxes");
    fs::write(p.root.join("borrow.click"), SCALAR_BOX_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SCALAR_BOX_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        (
            "    ensures result == x + 1u32;",
            "    ensures result == x + 2u32;",
            "ensures result == x + 2u32;",
        ),
        (
            "    ensures result == old(*b);",
            "    ensures result == old(*b) + 1u64;",
            "ensures result == old(*b) + 1u64;",
        ),
        (
            "    ensures make implies result == x;",
            "    ensures make implies result == 0u32;",
            "ensures make implies result == 0u32;",
        ),
        (
            "    ensures **b == old(**b) + 1u32;",
            "    ensures **b == old(**b) + 2u32;",
            "ensures **b == old(**b) + 2u32;",
        ),
        (
            "fn scalar_boxes::lent(x: u32) -> u32 {\n    requires x < 100u32;\n    ensures result == x + 1u32;",
            "fn scalar_boxes::lent(x: u32) -> u32 {\n    requires x < 100u32;\n    ensures result == x;",
            "fn scalar_boxes::lent(x: u32) -> u32 {\n    requires x < 100u32;\n    ‸ensures result == x;",
        ),
    ] {
        assert!(SCALAR_BOX_SIDECAR.contains(before), "{before}");
        let invalid = SCALAR_BOX_SIDECAR.replacen(before, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim the scalar-box program does not meet must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = claims::named_in_failure(&invalid, &prepared, expected);
        assert!(rendered.contains(&expected), "{rendered}");
    }
    // `unbox` frees the box it is given. A box passed by value is consumed
    // with no clause written, and a contract that keeps it is refused.
    let clause = "    consumes Box<u64>(b);\n";
    assert_eq!(SCALAR_BOX_SIDECAR.matches(clause).count(), 1);
    let derived = SCALAR_BOX_SIDECAR.replacen(clause, "", 1);
    ProgramVerificationSession::new_program_prepared(&derived, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    let kept = SCALAR_BOX_SIDECAR.replacen(clause, "    owns Box<u64>(b);\n", 1);
    let error = ProgramVerificationSession::new_program_prepared(&kept, &prepared)
        .err()
        .expect("a caller cannot keep a box the callee frees");
    let report = error.report();
    let expected = claims::named_in_failure(&kept, &prepared, "owns Box<u64>(b);");
    assert!(report.contains(&expected), "{report}");
}

const ZERO_SIZED_BOX_SIDECAR: &str =
    include_str!("../design/charon-trial/zero-sized-boxes/marker.click");

// A box of a zero-sized type owns a zero-byte allocation: `Box::new(Marker)`
// returns a non-null pointer whose allocation and `*b` are empty ranges,
// and its drop frees no block.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust zero-sized box fixture"]
fn charon_zero_sized_boxes_own_a_zero_byte_allocation() {
    let p = Project::from_fixture("design/charon-trial/zero-sized-boxes");
    fs::write(p.root.join("borrow.click"), ZERO_SIZED_BOX_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(ZERO_SIZED_BOX_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    let produced = "    produces Box<zero_sized_boxes::Marker>(result);\n";
    assert!(ZERO_SIZED_BOX_SIDECAR.contains(produced));
    for (after, expected) in [
        (
            "    produces Box<zero_sized_boxes::Marker>(result);\n    ensures result == 0;\n",
            "ensures result == 0;",
        ),
        (
            "    produces allocation(result, 1);\n",
            "produces allocation(result, 1);",
        ),
    ] {
        let invalid = ZERO_SIZED_BOX_SIDECAR.replacen(produced, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim the zero-sized box does not meet must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = claims::named_in_failure(&invalid, &prepared, expected);
        assert!(rendered.contains(&expected), "{rendered}");
    }
}

const GENERIC_BOX_SIDECAR: &str = include_str!("../design/charon-trial/generic-boxes/boxes.click");

// A box of an abstract `T` holds its type resource, `Box<T>(b)`: its
// allocation, `sizeof(T)` bytes, possibly 0, and its value. `boxed<T>` and
// `unboxed<T>` are verified once with no case split, and `unboxed(boxed(x))`
// returns `x` at `u32` and runs at the zero-sized `Marker`. A generic claim
// true only for some `T` is refused.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust generic box fixture"]
fn charon_generic_boxes_verify_once_for_every_type() {
    let p = Project::from_fixture("design/charon-trial/generic-boxes");
    fs::write(p.root.join("borrow.click"), GENERIC_BOX_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(GENERIC_BOX_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    // Only boxed and unboxed bind T. Their Copy bounds cannot erase
    // an undeclared resource in the caller.
    let stray = GENERIC_BOX_SIDECAR.replace(
        "fn generic_boxes::round_trip(x: u32) -> u32 {",
        "fn generic_boxes::round_trip(x: u32) -> u32 {\n    consumes T(x);",
    );
    let error = ProgramVerificationSession::new_program_prepared(&stray, &prepared)
        .err()
        .expect("round_trip has no T");
    assert!(error.message().contains("unknown resource `T`"), "{error}");
    // A box passed by value is consumed with no clause written.
    let clause = "    consumes Box<T>(b);\n";
    assert_eq!(GENERIC_BOX_SIDECAR.matches(clause).count(), 1);
    let derived = GENERIC_BOX_SIDECAR.replacen(clause, "", 1);
    ProgramVerificationSession::new_program_prepared(&derived, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    for (before, after, expected) in [
        // `sizeof(T)` may be 0.
        (
            "    ensures result != 0;\n",
            "    ensures result != 0;\n    ensures sizeof(T) > 0;\n",
            "ensures sizeof(T) > 0;",
        ),
        // A caller cannot keep a box the callee frees.
        (
            "    consumes Box<T>(b);\n",
            "    owns Box<T>(b);\n",
            "owns Box<T>(b);",
        ),
        (
            "fn generic_boxes::round_trip(x: u32) -> u32 {\n    ensures result == x;",
            "fn generic_boxes::round_trip(x: u32) -> u32 {\n    ensures result == x + 1u32;",
            "ensures result == x + 1u32;",
        ),
    ] {
        assert!(GENERIC_BOX_SIDECAR.contains(before), "{before}");
        let invalid = GENERIC_BOX_SIDECAR.replacen(before, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim the generic box does not meet must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = claims::named_in_failure(&invalid, &prepared, expected);
        assert!(rendered.contains(&expected), "{expected}: {rendered}");
    }
}

// The compiler uses raw pointers to dereference boxes. A source pointer
// with the same representation cannot be imported as an owning payload.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon capture of raw pointer payloads"]
fn charon_raw_pointer_fields_cannot_acquire_a_box_resource() {
    for ty in [
        "Option<*const u32>",
        "Option<*mut u32>",
        "Result<*mut u32, u8>",
    ] {
        let p = Project::new(&format!("pub fn pass(input: {ty}) -> {ty} {{ input }}"));
        let error = p
            .refresh()
            .expect_err("a raw pointer cannot be imported as a box");
        assert!(error.contains("raw pointer type"), "{ty}: {error}");
        assert!(!p.artifact("borrow.rs").exists());
    }
}

// An address can survive a write to a box. Equal box *values* at the
// two states would require the old contents to have survived it too.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust quantified owner values"]
fn charon_quantified_owner_equality_includes_entry_contents() {
    let p = Project::new("pub fn change(mut b: Box<u32>) -> Box<u32> { *b = 0; b }");
    let source = r#"verifying "borrow.rs";
fn change(b: Box<u32>) -> Box<u32> {
    consumes Box<u32>(b);
    produces Box<u32>(result);
    requires *b == 1u32;
    ensures forall (v: Box<u32>) { b == old(v) implies result == old(v) };
} by {
    unfold(Box<u32>(b));
    step_until(function.exit);
    have *result == 0u32;
    fold(Box<u32>(result));
}
"#;
    fs::write(p.root.join("borrow.click"), source).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let error = verify_rust_proof_after(source, &prepared, "fn change(")
        .expect_err("the payload changed even though the address is the same");
    let report = error.report();
    assert!(
        report.contains("ensures forall") && report.contains("old(*v)"),
        "{report}"
    );
}

const OWNED_OPTIONS_SIDECAR: &str = include_str!("../design/charon-trial/owned-options/slot.click");

// A generic body sees an opaque `v: T` and cannot change what it owns. The
// same clause at `T = Box<u32>` speaks of the box's contents too, which a
// function not holding `v` may have written.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon capture of a generic caller"]
fn charon_a_generic_contract_cannot_keep_a_quantified_owner_unchanged() {
    let p = Project::new(
        "pub fn g<T>(x: T, y: &mut u32) -> T { *y = 0; x }\n\
         pub fn f() -> u32 { let mut b = Box::new(5u32); let k = Box::new(1u32); let _r = g(k, &mut b); *b }",
    );
    fs::write(
        p.project_file(),
        r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}},
            "crate": {"name": "borrow", "edition": "2021", "features": [],
                      "roots": ["borrow::g", "borrow::f"], "files": ["borrow.rs"]}}}}"#,
    )
    .unwrap();
    let source = r#"verifying "borrow.rs";
fn borrow::g<T>(x: T, y: &mut u32) -> T {
    ensures result == x;
    ensures *y == 0u32;
}
fn borrow::f() -> u32 {
    ensures result == 0u32;
} by {
    step_until(statement(2).call(0).entry);
    fold(Box<u32>(k));
    step();
    unfold(Box<u32>(statement(2).call(0).result));
    step_until(function.exit);
    close();
}
"#;
    fs::write(p.root.join("borrow.click"), source).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    // The caller would conclude that `b` still holds 5.
    let invalid = source
        .replace(
            "ensures *y == 0u32;",
            "ensures forall (v: T) { v == old(v) };",
        )
        .replace("ensures result == 0u32;", "ensures result == 5u32;")
        .replace(
            "    unfold(",
            "    instantiate(forall (v: Box<u32>) { v == at(statement(2).call(0).entry, v) }, b);\n    unfold(",
        );
    // A `Copy` bound the Rust source does not have is refused for itself.
    let bounded = invalid.replace("fn borrow::g<T>", "fn borrow::g<T: Copy>");
    assert_ne!(bounded, invalid);
    for (invalid, expected) in [
        (invalid, "reads a quantified value at another program point"),
        (
            bounded,
            "`T: Copy` is not a bound of `borrow::g` in the Rust source",
        ),
    ] {
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a generic function cannot keep every value unchanged");
        let report = error.report();
        assert!(report.contains(expected), "{report}");
    }

    // Where the source does have the bound, it does not lift the rule.
    fs::write(
        p.root.join("borrow.rs"),
        "pub fn g<T: Copy>(x: T, y: &mut u32) -> T { *y = 0; x }\n\
         pub fn f() -> u32 { let mut b = 5u32; let _r = g(1u32, &mut b); b }",
    )
    .unwrap();
    let source = r#"verifying "borrow.rs";
fn borrow::g<T: Copy>(x: T, y: &mut u32) -> T {
    ensures *y == 0u32;
}
fn borrow::f() -> u32 { ensures result == 0u32; }
"#;
    fs::write(p.root.join("borrow.click"), source).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    let invalid = source.replace(
        "ensures *y == 0u32;",
        "ensures forall (v: T) { v == old(v) };",
    );
    let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
        .err()
        .expect("a `Copy` bound does not lift the rule");
    let report = error.report();
    assert!(
        report.contains("reads a quantified value at another program point"),
        "{report}"
    );
}

// A call can drop the value `*p` held, and the allocator can give its address
// to the box the call returns: the address says nothing of the contents.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon capture of a generic caller"]
fn charon_a_dropped_owner_is_not_unchanged_at_a_reused_address() {
    let p = Project::new(
        "pub fn g<T>(p: &mut T, x: T, n: u32) -> Box<u32> { *p = x; Box::new(n) }\n\
         pub fn f(a: &mut Box<u32>, x: Box<u32>, n: u32) -> Box<u32> { g(a, x, n) }",
    );
    fs::write(
        p.project_file(),
        r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}},
            "crate": {"name": "borrow", "edition": "2021", "features": [],
                      "roots": ["borrow::g", "borrow::f"], "files": ["borrow.rs"]}}}}"#,
    )
    .unwrap();
    let source = r#"verifying "borrow.rs";
fn borrow::g<T>(p: &mut T, x: T, n: u32) -> Box<u32> {
    owns *p;
    consumes T(*p);
    requires Destruct::ready<T>(*p);
    produces T(*p);
    produces Box<u32>(result);
    ensures *result == n;
    ensures *p == x;
} by {
    step_until(function.exit);
    fold(Box<u32>(result));
    close();
}
fn borrow::f(a: &mut Box<u32>, x: Box<u32>, n: u32) -> Box<u32> {
    owns *a;
    consumes Box<u32>(*a);
    consumes Box<u32>(x);
    produces Box<u32>(*a);
    produces Box<u32>(result);
    ensures *result == n;
} by {
    step_until(statement(0).call(0).entry);
    step();
    step_until(function.exit);
    close();
}
"#;
    fs::write(p.root.join("borrow.click"), source).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    let invalid = source.replace(
        "    ensures *p == x;",
        "    ensures *p == x;\n    ensures forall (v: T) { old(*p) == v implies v == old(v) };",
    );
    assert_ne!(invalid, source);
    let report = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
        .err()
        .expect("the old value was dropped")
        .report();
    assert!(
        report.contains("reads a quantified value at another program point"),
        "{report}"
    );
}

// An arm's `==` compares a box by address, so a generic clause may match on an
// option the call drops. If that `==` ever compared contents, the caller below
// would learn them, and the clause would need the rule for quantified values.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon capture of a generic caller"]
fn charon_a_match_on_a_dropped_option_gives_a_caller_no_contents() {
    let p = Project::new(
        "pub fn g<T>(o: Option<T>, n: u32) -> Box<u32> { drop(o); Box::new(n) }\n\
         pub fn f(o: Option<Box<u32>>, n: u32) -> Box<u32> { g(o, n) }",
    );
    fs::write(
        p.project_file(),
        r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}},
            "crate": {"name": "borrow", "edition": "2021", "features": [],
                      "roots": ["borrow::g", "borrow::f"], "files": ["borrow.rs"]}}}}"#,
    )
    .unwrap();
    let source = r#"verifying "borrow.rs";
fn borrow::g<T>(o: Option<T>, n: u32) -> Box<u32> {
    consumes Option<T>(o);
    requires Destruct::ready<Option<T>>(o);
    produces Box<u32>(result);
    ensures *result == n;
    ensures match o { Option::None => true, Option::Some(v) => (v == old(v)) };
}
fn borrow::f(o: Option<Box<u32>>, n: u32) -> Box<u32> {
    consumes Option<Box<u32>>(o);
    produces Box<u32>(result);
    ensures *result == n;
} by {
    match o {
        Option::None => { step_until(function.exit); close(); },
        Option::Some(b) => {
            step_until(statement(0).call(0).entry);
            step();
            have match Option<Box<u32>>::Some(b) {
                Option::None => true,
                Option::Some(v) => (v == at(statement(0).call(0).entry, v))
            };
            step_until(function.exit);
            close();
        },
    }
}
"#;
    fs::write(p.root.join("borrow.click"), source).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    let fact = "at(statement(0).call(0).entry, v))\n            };";
    let invalid = source.replace(
        fact,
        &format!(
            "{fact}\n            have *b == at(statement(0).call(0).entry, *b) by {{\n\
             if *b == at(statement(0).call(0).entry, *b) {{ close(); }} else {{ close(); }}\n}}"
        ),
    );
    assert_ne!(invalid, source);
    let report = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
        .err()
        .expect("the box was dropped")
        .report();
    assert!(
        report.contains("could not establish") && report.contains("*b == at("),
        "{report}"
    );
}

#[cfg(not(feature = "fast-gate"))]
fn check_rust_round_trip(directory: &str, sidecar: &str) -> String {
    check_project_round_trip(&Project::from_fixture(directory), sidecar)
}

#[cfg(not(feature = "fast-gate"))]
fn check_project_round_trip(p: &Project, sidecar: &str) -> String {
    // `Project::cli` leaves audits out unless the whole nightly suite runs.
    let output = Command::new(env!("CARGO_BIN_EXE_click"))
        .args(["audit", "raise-lower", "--records"])
        .arg(p.root.join("records"))
        .arg(p.root.join(sidecar))
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&output.stdout) + String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{report}");
    // The audit reports a failing fact without failing, and also succeeds
    // when a proof does not verify and it checks nothing.
    assert!(!report.contains("did not verify"), "{report}");
    assert!(!report.contains(" of 0 facts checked"), "{report}");
    assert!(report.contains("audit: 0 failing of "), "{report}");
    fs::read_to_string(p.root.join("records/raise-lower.tsv")).unwrap()
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: raise-lower audit"]
fn charon_symbolic_pointer_matches_retain_their_memory_facts() {
    let records = check_rust_round_trip("design/charon-trial/loan-groups", "slots.click");
    // Shared reads name a saved call result. The mutable caller gives
    // the same result a proof name before taking the selected value.
    for (kind, source) in [
        ("MemoryLoadable", "match statement("),
        ("ResourceContains", "match item "),
    ] {
        assert!(
            records.lines().any(|line| {
                let fields: Vec<_> = line.split('\t').collect();
                fields[2] == kind
                    && fields[6].contains(source)
                    && fields[7].contains("Result::Ok(")
                    && fields[7].contains("Result::Err(")
            }),
            "missing {kind} through a pointer match"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: raise-lower audit"]
fn charon_borrowed_result_containment_round_trips_through_a_match() {
    let records = check_rust_round_trip("design/charon-trial/structural-loans", "slots.click");
    // The same crate also returns Option<&T>. Its pointer layout must
    // not replace the caller's Option<Box<T>> in a raised constructor.
    assert!(
        records
            .lines()
            .filter_map(|row| row.split('\t').nth(7))
            .any(|raised| raised.contains("Option<*mut Option<Box<T>>>::Some(x)"))
    );
    assert!(
        records
            .lines()
            .filter_map(|row| row.split('\t').nth(6))
            .any(|fact| {
                fact.starts_with("contains(write_item<Option<Box<T>>>(match item")
                    && fact.ends_with(", write_slot<Option<Box<T>>>(x))")
            })
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: raise-lower audit"]
fn charon_enum_payload_containment_round_trips_through_nested_binders() {
    let records = check_rust_round_trip("design/charon-trial/owned-variants", "slot.click");
    let mut facts = records.lines().filter_map(|row| row.split('\t').nth(6));
    // The same pattern binding is both an owned child of Err and the
    // parent of Some's box. Check that both facts actually occurred.
    assert!(
        facts
            .clone()
            .any(|fact| fact.starts_with("contains(Result<")
                && fact.ends_with(", Option<Box<E>>(o))"))
    );
    assert!(facts.any(|fact| fact == "contains(Option<Box<E>>(o), Box<E>(b))"));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: nested enum owners and search-free proof replay"]
fn charon_declared_enum_fields_compose_at_their_actual_arguments() {
    let source = include_str!("../design/charon-trial/enum-composition/slot.click");
    let prepared = replay_rust_functions(
        "enum-composition",
        source,
        &["collect", "unpack", "dispose", "pack", "take"],
    );
    for (function, before, after, expected) in [
        (
            "dispose",
            "match batch {",
            "unfold(enum_composition::Batch<E, T>(batch));\n            match batch {",
            "needs a known enum constructor",
        ),
        (
            "dispose",
            "unfold(Box<T>(e));",
            "unfold(Box<E>(e));",
            "does not match the parameter type",
        ),
        (
            "unpack",
            "fold(Result<Vec<Option<Box<T>>>, Box<E>>(result));",
            "fold(enum_composition::Batch<T, E>(input));\n            fold(Result<Vec<Option<Box<T>>>, Box<E>>(result));",
            "missing resource fact",
        ),
        (
            "take",
            "fold(Option<T>(result));",
            "fold(Option<enum_composition::Tagged<T>>(input));\n                    fold(Option<T>(result));",
            "missing resource fact",
        ),
        // The layout of Option<u32> is no guarantee about Option<T>.
        (
            "take",
            "-> Option<T> {",
            "-> Option<T> {\n    ensures sizeof(Option<T>) == 8u64;",
            "unclosed goal",
        ),
        (
            "take",
            "-> Option<T> {",
            "-> Option<T> {\n    ensures alignof(Option<T>) == 4u64;",
            "unclosed goal",
        ),
    ] {
        let invalid = source.replacen(before, after, 1);
        assert_ne!(invalid, source);
        let head = format!("fn enum_composition::{function}<");
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("an instance must respect its own field types, resources and layout");
        let report = error.report();
        assert!(report.contains(expected), "{report}");
    }
    let records = check_rust_round_trip("design/charon-trial/enum-composition", "slot.click");
    let mut facts = records.lines().filter_map(|row| row.split('\t').nth(6));
    assert!(
        facts.any(|fact| fact == "contains(enum_composition::Envelope<T, E>(input), Box<T>(b))")
    );
    assert!(facts.any(|fact| fact.starts_with("contains(Option<enum_composition::Tagged<T>>(input), T(")));
}

#[test]
fn charon_crate_enum_payloads_are_written_with_their_type() {
    let source = include_str!("../design/charon-trial/crate-enum-payloads/slot.click");
    let p = Project::from_fixture("design/charon-trial/crate-enum-payloads");
    let prepared = prepared_sidecar(&p.root.join("slot.click")).unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    // Each claim is well typed and false: the proof refuses it, not the type.
    let module = "crate_enum_payloads";
    for (before, after) in [
        (
            "Bit>::Some(b);",
            "Bit>::Some(crate_enum_payloads::Bit::One);",
        ),
        ("result != Option", "result == Option"),
        ("*slot == Option", "*slot != Option"),
        ("Err(7u32)", "Err(8u32)"),
        (
            "Some(Option<crate_enum_payloads::Bit>::Some(b))",
            "Some(Option<crate_enum_payloads::Bit>::None)",
        ),
        ("Cell::Plain(b)", "Cell::Spare(b)"),
        (
            "Cell::Nested(s)",
            "Cell::Nested(crate_enum_payloads::Slot<u32>::Free)",
        ),
        ("Bit>::Full(b)", "Bit>::Free"),
        (
            "Tagged(bit, tag)",
            "Tagged(crate_enum_payloads::Bit::Zero, tag)",
        ),
        ("Vec<u32>>::Some(v)", "Vec<u32>>::None"),
        (
            "result == crate_enum_payloads::Cell::Empty",
            "result != crate_enum_payloads::Cell::Empty",
        ),
        ("(job != crate_enum_payloads::Job::Pending)", "true"),
    ] {
        assert_eq!(source.matches(before).count(), 1, "{before}");
        let at = source.find(before).unwrap();
        let start = source[..at].rfind(&format!("fn {module}::")).unwrap();
        let head = &source[start..start + source[start..].find('(').unwrap() + 1];
        // Drop the written proof, so that only the clause can fail.
        let invalid = source.replacen(before, after, 1).replacen(
            "    have result == Option::Some(b);\n    close();\n",
            "",
            1,
        );
        let report = verify_rust_proof_after(&invalid, &prepared, head)
            .expect_err(after)
            .report();
        // Dropping the vector asks for what the last clause no longer says.
        let refusal = if after == "true" {
            "precondition clause"
        } else {
            "unclosed goal"
        };
        assert!(report.contains(refusal), "{after}: {report}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: search-free replay of crate enum payloads"]
fn charon_crate_enum_payload_proofs_expand_and_replay() {
    let source = include_str!("../design/charon-trial/crate-enum-payloads/slot.click");
    replay_rust_functions(
        "crate-enum-payloads",
        source,
        &[
            "wrap", "clear", "checked", "twice", "plain", "nested", "fill", "tagged", "keep",
            "empty", "finish",
        ],
    );
    // A `have` prints the payload type that its author left out.
    let p = Project::from_fixture("design/charon-trial/crate-enum-payloads");
    let line = 1 + source
        .lines()
        .position(|line| line.contains("have result == Option::Some(b);"))
        .unwrap();
    let sidecar = p.root.join("slot.click");
    let click = |arguments: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_click"))
            .args(arguments)
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{report}");
    };
    let site = format!("{}:{line}", sidecar.display());
    click(&["expand", "--in-place", &site]);
    let expanded = fs::read_to_string(&sidecar).unwrap();
    assert!(
        !expanded.contains("have result == Option::Some(b);"),
        "{expanded}"
    );
    click(&["verify", sidecar.to_str().unwrap()]);
    check_rust_round_trip("design/charon-trial/crate-enum-payloads", "slot.click");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon extraction of a recursive enum"]
fn charon_refuses_recursive_enum_payloads() {
    let project = Project::new(
        "pub enum List { Many(Vec<List>), Empty }
         pub fn dispose(x: List) { let _ = x; }",
    );
    let error = project.refresh().unwrap_err();
    assert!(error.contains("recursive enum payload"), "{error}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: stored enum layouts and adjacent field writes"]
fn charon_stored_enums_use_the_compiler_size_and_alignment() {
    let source = include_str!("../design/charon-trial/enum-layouts/slot.click");
    let prepared = replay_rust_functions(
        "enum-layouts",
        source,
        &["store", "store_count", "take", "read", "write", "tiny"],
    );
    for (function, before, after) in [
        (
            "store",
            "sizeof(Option<u32>) == 8u64",
            "sizeof(Option<u32>) == 4u64",
        ),
        (
            "store",
            "alignof(Option<u32>) == 4u64",
            "alignof(Option<u32>) == 8u64",
        ),
        ("store", "s.count == old(s.count)", "s.count == n"),
        (
            "store_count",
            "s.value == old(s.value)",
            "s.value == Option<u32>::None",
        ),
        ("write", "f.after == old(f.after)", "f.after == n"),
        (
            "tiny",
            "alignof(enum_layouts::Mark<u8>) == 1u64",
            "alignof(enum_layouts::Mark<u8>) == 4u64",
        ),
    ] {
        let invalid = source.replacen(before, after, 1);
        assert_ne!(invalid, source);
        let head = format!("fn enum_layouts::{function}(");
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("layout and preserved fields must agree with the capture");
        let report = error.report();
        assert!(report.contains("unclosed goal"), "{function}: {report}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: generic enum Drop and post-destructor field cleanup"]
fn charon_enum_drop_calls_the_checked_method_before_dropping_fields() {
    let source = include_str!("../design/charon-trial/enum-drop/slot.click");
    let prepared =
        replay_rust_functions("enum-drop", source, &["dispose", "explicit", "constructed"]);
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    // The destructor reads a materialized constructor. The proof can
    // name the same storage that the precondition raiser uses.
    let fold = "fold(enum_drop::Cleanup<T>(enum_drop::Cleanup<T>::Value(x)));";
    for path in [
        "enum_drop::constructed",
        r#""slot.rs"::enum_drop::constructed"#,
    ] {
        let named = source.replacen(
            fold,
            &format!(
                "have {path}.compound_literal(0) == enum_drop::Cleanup<T>::Value(x);\n    {fold}"
            ),
            1,
        );
        assert_ne!(named, source);
        verify_rust_proof_after(&named, &prepared, "fn enum_drop::constructed<")
            .unwrap_or_else(|error| panic!("{}", error.report()));
    }
    let records = check_rust_round_trip("design/charon-trial/enum-drop", "slot.click");
    assert!(
        records
            .lines()
            .any(|row| row.contains(".compound_literal(0)") && row.contains("Pending"))
    );
    for (function, before, after, expected) in [
        (
            "fn drop(&",
            "have *n == 0u32;",
            "have *n == 1u32;",
            "could not establish",
        ),
        (
            "fn enum_drop::dispose<",
            "requires a != enum_drop::Cleanup<T>::Pending;",
            "",
            "precondition clause",
        ),
        (
            "fn enum_drop::explicit(",
            "requires a != enum_drop::Cleanup<u32>::Pending;",
            "",
            "precondition clause",
        ),
    ] {
        let invalid = source.replacen(before, after, 1);
        assert_ne!(invalid, source);
        let error = verify_rust_proof_after(&invalid, &prepared, function)
            .expect_err("destructors and their callers must each prove their obligations");
        let report = error.report();
        assert!(report.contains(expected), "{report}");
    }
    // A destructor need not guarantee the same variant. It is sufficient
    // to exclude Pending for these callers, who match the resulting value.
    let changed = source.replace(
        "ensures *self == old(*self);",
        "ensures *self != enum_drop::Cleanup<T>::Pending;",
    );
    let (matching_callers, _) = changed.split_once("fn enum_drop::constructed").unwrap();
    ProgramVerificationSession::new_program_prepared(matching_callers, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    // The temporary's proof instead opens the original Value(x).
    // The weaker contract no longer gives it that resource.
    let error = verify_rust_proof_after(&changed, &prepared, "fn enum_drop::constructed<")
        .expect_err("the method may have replaced the constructed value");
    assert!(
        error.report().contains("missing resource fact"),
        "{}",
        error.report()
    );
    // Both the generic method and its concrete instance take &mut self.
    // Only a postcondition can justify matching on the original value.
    let weak = source
        .replace("ensures *self == old(*self);", "ensures true;")
        .replace("match a {", "have a == old(a);\n    match a {");
    for head in ["fn enum_drop::dispose<", "fn enum_drop::explicit("] {
        let error = verify_rust_proof_after(&weak, &prepared, head)
            .expect_err("the called contract no longer preserves the discriminant");
        let report = error.report();
        assert!(
            report.contains("could not establish") && report.contains("old(a)"),
            "{report}"
        );
    }

    let (_, callers) = source.split_once("fn enum_drop::dispose").unwrap();
    let absent = format!("verifying \"slot.rs\";\nfn enum_drop::dispose{callers}");
    for head in ["fn enum_drop::dispose<", "fn enum_drop::explicit("] {
        let error = verify_rust_proof_after(&absent, &prepared, head)
            .expect_err("neither an abstract nor a concrete call may bypass Drop");
        let report = error.report();
        let report = click::languages::rust::names::display_rust_names(&report);
        assert!(
            report.contains("no contract") && report.contains("Drop>::drop"),
            "{report}"
        );
    }
}

/// `Pair<T, T>` names only the block's own parameters, as the generic head
/// `Pair<A, B>` does, but is an instance with no body of its own.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon extraction of a generic destructor"]
fn charon_a_destructor_contract_at_an_instance_has_no_body_to_verify() {
    let p = Project::isolated(
        "pub enum Pair<A, B> { Left(A), Right(B), Pending }
         impl<A, B> Drop for Pair<A, B> {
             fn drop(&mut self) { if let Self::Pending = self { panic!() } }
         }
         pub fn release<T>(pair: Pair<T, T>) { let _pair = pair; }",
    );
    fs::write(
        p.project_file(),
        r#"{"units": {"pairs": {"language": "rust", "sources": {"borrow.rs": {}},
            "crate": {"name": "pairs", "edition": "2021", "features": [],
                "roots": ["pairs::release"], "files": ["borrow.rs"]}}}}"#,
    )
    .unwrap();
    let instance = "impl<T> Drop for pairs::Pair<T, T> { fn drop(&mut self) { ensures true; } }
        fn pairs::release<T>(pair: pairs::Pair<T, T>) { ensures true; }";
    let generic = "impl<A, B> Drop for pairs::Pair<A, B> {
            fn drop(&mut self) {
                requires *self != pairs::Pair<A, B>::Pending;
                ensures *self == old(*self);
            } by {
                match *self {
                    pairs::Pair::Left(a) => { step_until(function.exit); },
                    pairs::Pair::Right(b) => { step_until(function.exit); },
                    pairs::Pair::Pending => { have false; step_until(function.exit); },
                }
            }
        }
        fn pairs::release<T>(pair: pairs::Pair<T, T>) {
            requires pair != pairs::Pair<T, T>::Pending;
            ensures true;
        } by {
            match pair {
                pairs::Pair::Left(a) => { step_until(function.exit); },
                pairs::Pair::Right(b) => { step_until(function.exit); },
                pairs::Pair::Pending => { have false; step_until(function.exit); },
            }
        }";
    for (contracts, verifies) in [(instance, false), (generic, true)] {
        fs::write(
            p.root.join("borrow.click"),
            format!("verifying \"borrow.rs\";\n{contracts}"),
        )
        .unwrap();
        let output = p.cli(&["verify"]);
        let report =
            String::from_utf8_lossy(&output.stdout) + String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), verifies, "{report}");
        assert!(
            verifies || report.contains("has no body of its own to verify"),
            "{report}"
        );
    }
}

const COMPOSABLE_DROP: &str = include_str!("../design/charon-trial/composable-drop/slot.click");

// All nesting depths and type arguments share one checked body. V occurs
// only below a second vector, reached through the outer option.
#[test]
fn charon_composable_drop_reuses_one_consuming_body() {
    use click::languages::rust::names::display_rust_names;

    let p = Project::from_fixture("design/charon-trial/composable-drop");
    fs::write(p.root.join("borrow.click"), COMPOSABLE_DROP).unwrap();
    let prepared = p.prepared().unwrap();
    let functions = &prepared.export().functions;
    let glue = |ty: &str| {
        let label = format!("<composable_drop::Cleanup<{ty}> as Destruct>::drop_glue");
        functions
            .iter()
            .find(|f| display_rust_names(&f.name) == label)
            .unwrap_or_else(|| panic!("missing {label}"))
    };
    let generic = glue("T");
    assert!(generic.mir.is_some());
    assert!(generic.instance_of.is_none());
    for instance in [glue("U"), glue("V"), glue("u32")] {
        assert!(instance.mir.is_none());
        assert_eq!(instance.instance_of.as_ref(), Some(&generic.name));
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: composing a consuming destructor with enum and collection owners"]
fn charon_composable_drop_checks_the_active_payload_and_every_live_element() {
    let source = COMPOSABLE_DROP;
    let prepared = replay_rust_functions(
        "composable-drop",
        source,
        &[
            "optional",
            "parcel",
            "batch",
            "wrapped",
            "singleton",
            "recover",
            "optional_batch",
            "parcels",
            "occupied",
            "recover_slot",
            "nested_batch",
            "groups",
            "packed_row",
            "recover_row",
        ],
    );
    verify_and_replay_rust_contract(
        source,
        &prepared,
        "requires forall (p: Box<T>) { self == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) };\n    } ‸by {",
    );
    let records = check_rust_round_trip("design/charon-trial/composable-drop", "slot.click");
    assert!(
        records
            .lines()
            .any(|row| row.contains("Pending") && row.contains("vec::get"))
    );
    for (function, before, after, expected) in [
        // Losing the condition on the glue must fail inside its proof.
        (
            "fn drop_glue(",
            "requires self != composable_drop::Cleanup<T>::Pending;",
            "",
            "precondition clause",
        ),
        (
            "fn composable_drop::parcel<",
            "requires x != composable_drop::Cleanup<U>::Pending;",
            "",
            "precondition clause",
        ),
        (
            "fn composable_drop::batch<",
            "j < vec::len(a) implies",
            "j < 0u64 implies",
            "precondition clause",
        ),
        (
            "fn composable_drop::wrapped(",
            "requires forall (j: usize) { j < vec::len(a) implies vec::get(a, j) != composable_drop::Cleanup<u32>::Pending };",
            "",
            "precondition clause",
        ),
        (
            "fn composable_drop::optional<",
            "requires a != Option<composable_drop::Cleanup<T>>::Some(composable_drop::Cleanup<T>::Pending);",
            "",
            "could not establish",
        ),
        (
            "fn composable_drop::optional_batch<",
            "Option::Some(x) => (x != composable_drop::Cleanup<U>::Pending",
            "Option::Some(x) => (true",
            "precondition clause",
        ),
        // A present row has its own length and an independent index.
        (
            "fn composable_drop::nested_batch<",
            "k < vec::len(row)",
            "k < vec::len(a)",
            "precondition clause",
        ),
        (
            "fn composable_drop::nested_batch<",
            "vec::get(row, k)",
            "vec::get(row, j)",
            "precondition clause",
        ),
        // The result of new no longer owns the row after push.
        (
            "fn composable_drop::packed_row<",
            "::Some(row)));",
            "::Some(statement(0).call(0).result)));",
            "missing resource fact",
        ),
        // Neither field of Pair can stand in for the other one.
        (
            "fn composable_drop::parcels<",
            "y == composable_drop::Cleanup<U>::Value(w) implies Destruct::ready<U>(*w)",
            "true",
            "precondition clause",
        ),
        (
            "fn composable_drop::parcels<",
            "and (second != composable_drop::Cleanup<u32>::Pending)",
            "and true",
            "precondition clause",
        ),
        // A container cannot supply a second copy of its element's owner.
        (
            "fn composable_drop::batch<",
            "fn drop_glue(self) {",
            "fn drop_glue(self) { consumes composable_drop::Cleanup<T>(self); consumes composable_drop::Cleanup<T>(self);",
            "consuming cleanup requires",
        ),
    ] {
        let invalid = source.replacen(before, after, 1);
        assert_ne!(invalid, source, "{function}: could not find {before}");
        let Err(error) = verify_rust_proof_after(&invalid, &prepared, function) else {
            panic!("{function}: verified after replacing {before} with {after}");
        };
        let report = error.report();
        assert!(report.contains(expected), "{function}: {report}");
    }
    let (drop, rest) = source.split_once("impl<T> Destruct").unwrap();
    let (glue, users) = rest.split_once("// Scope exit").unwrap();
    let missing_glue = format!("{drop}// Scope exit{users}");
    let error = verify_rust_proof_after(&missing_glue, &prepared, "fn composable_drop::batch<")
        .expect_err("the collection needs a checked element contract");
    assert!(
        error.report().contains("missing consuming Destruct"),
        "{}",
        error.report()
    );

    let missing_method = format!(
        "import click::rust::vec;\nverifying \"slot.rs\";\nimpl<T> Destruct{glue}// Scope exit{users}"
    );
    let error = verify_rust_proof_after(&missing_method, &prepared, "fn drop_glue(")
        .expect_err("the consuming glue must call the user method");
    assert!(error.report().contains("no contract"), "{}", error.report());
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon extraction of a collection destructor callback"]
fn charon_collection_drop_cannot_hide_recursive_cleanup() {
    const PROOF: &str = r#"import click::rust::vec;
        verifying "borrow.rs";
        impl Drop for Item {
            fn drop(&mut self) { ensures *self == old(*self); }
        }
        impl Destruct for Item {
            fn drop_glue(self) {} by {
                step_until(call(Item::drop, 0).entry);
                step();
                match self {
                    Item::Heap(b) => {
                        unfold(Item(self));
                        unfold(Box<u32>(b));
                        step_until(function.exit);
                    },
                    Item::End => { step_until(function.exit); },
                }
            }
        }
        impl Drop for Flag {
            fn drop(&mut self) { ensures *self == old(*self); }
        }
        impl Destruct for Flag {
            fn drop_glue(self) { ensures true; }
        }
        fn release(v: Vec<Item>, flags: Vec<Vec<Option<Flag>>>) -> Option<Item> {}
    "#;
    // The enum names in these single-file instances are concrete types.
    // Flag owns nothing. Both collection calls and the checked method
    // must remain reachable even when no element needs a value guard.
    for body in [
        "",
        "let mut row = Vec::new(); row.push(Some(Flag::Done));
         let mut v = Vec::new(); v.push(row); drop(v);",
    ] {
        let p = Project::new(&format!(
            "pub enum Item {{ Heap(Box<u32>), End }}
             impl Drop for Item {{ fn drop(&mut self) {{}} }}
             pub enum Flag {{ Done, Active }}
             impl Drop for Flag {{ fn drop(&mut self) {{ {body} }} }}
             pub fn release(mut v: Vec<Item>, flags: Vec<Vec<Option<Flag>>>) -> Option<Item> {{ drop(flags); v.pop() }}"
        ));
        fs::write(p.root.join("borrow.click"), PROOF).unwrap();
        let output = p.cli(&["verify"]);
        let report =
            String::from_utf8_lossy(&output.stdout) + String::from_utf8_lossy(&output.stderr);
        if body.is_empty() {
            // Expanding this claim writes its proof inside the clause block.
            // The vector still sees an unconditional consuming contract.
            let prepared = p.prepared().unwrap();
            verify_and_replay_rust_contract(PROOF, &prepared, "fn drop_glue(self) { ‸ensures true");
            // The returned option's inferred ownership is the only claim.
            // Its proof goes after the contract, never on the return arrow.
            verify_and_replay_rust_contract_at(
                PROOF,
                &prepared,
                "-> Option<Item> {‸}",
                "-> Option<Item> {} ‸by {",
            );
            // Returning a bare enum inside an option must preserve the same
            // payload schema as the vector. The remaining elements use the
            // consuming method even when it has no explicit preconditions.
            assert!(output.status.success(), "{report}");
            assert!(
                report.lines().any(|line| {
                    line.contains("release ->")
                        && line.contains("Vec::drop<alloc::vec::Vec<core::option::Option<Flag>>>")
                        && line.contains("Vec::drop<core::option::Option<Flag>>")
                        && line.contains("Vec::drop<Item>")
                        && line.contains("Box::drop<u32>")
                }),
                "{report}"
            );
        } else {
            assert!(!output.status.success(), "{report}");
            assert!(
                report.contains("could not certify termination")
                    && report.contains("same call again"),
                "{report}"
            );
        }
    }
}

const INDEXED_OWNERS: &str = include_str!("../design/charon-trial/indexed-owners/items.click");

#[test]
fn charon_indexed_owners_keep_their_layout_and_expiry_receiver() {
    use click::languages::rust::{names::display_rust_names, schema::Type};

    let p = Project::from_fixture("design/charon-trial/indexed-owners");
    fs::write(p.root.join("borrow.click"), INDEXED_OWNERS).unwrap();
    let prepared = p.prepared().unwrap();
    let export = prepared.export();
    let method = |name: &str| {
        export
            .functions
            .iter()
            .find(|f| display_rust_names(&f.name) == name)
            .unwrap_or_else(|| panic!("missing {name}"))
    };
    let receiver = |name: &str| {
        let Type::Reference {
            mutable: true,
            pointee,
        } = &method(name).parameters[0].value_type
        else {
            panic!("{name} needs a mutable receiver");
        };
        pointee.as_ref()
    };
    let deque = receiver("VecDeque::pop_front<T>");
    let vector = receiver("Vec::push<T>");
    assert_ne!(deque, vector);
    // This capture supplies neither generic size. Only one library
    // declaration guarantees a fixed layout across all element types.
    let known = |ty: &Type| export.value_layouts.iter().any(|l| &l.value_type == ty);
    assert!(known(vector));
    assert!(!known(deque));
    let expiry = "VecDeque::index_mut::on_expiry<T>";
    assert_eq!(receiver(expiry), deque);
    assert_eq!(&method(expiry).parameters.last().unwrap().value_type, deque);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: cross-collection resource transfers, returned loans and nested cleanup"]
fn charon_indexed_owners_compose_without_sharing_authority() {
    let source = INDEXED_OWNERS;
    let prepared = replay_rust_functions(
        "indexed-owners",
        source,
        &[
            "pass",
            "relay",
            "cycle",
            "back_round_trip",
            "move_front",
            "middle",
            "middle_mut",
            "occupied",
            "take_middle",
            "rows",
            "columns",
        ],
    );
    for (function, before, after, expected) in [
        // The callee can transfer a deque once, even through a plain T.
        (
            "relay",
            "ensures result == q;",
            "produces VecDeque<Option<Box<T>>>(result); produces VecDeque<Option<Box<T>>>(result); ensures result == q;",
            "must return",
        ),
        (
            "move_front",
            "requires 0u64 < q.len();",
            "owns *q; consumes VecDeque<T>(*q); produces Vec<T>(*q); requires 0u64 < q.len();",
            "expects Vec<T>, got VecDeque<T>",
        ),
        (
            "middle",
            "requires 0u64 < q.len();",
            "",
            "unproved obligation",
        ),
        // A returned mutable loan keeps the backing until expiry.
        (
            "middle_mut",
            "requires 0u64 < q.len();",
            "owns *q; owns VecDeque<T>(*q); produces *result; produces T(*result); requires 0u64 < q.len();",
            "missing resource fact `owns VecDeque<T>",
        ),
        (
            "take_middle",
            "q[old(q.len()) / 2u64]",
            "q[0u64]",
            "unclosed goal: click::rust::deque::item(*q, 0u64)",
        ),
        // Each order needs the consuming guard on the innermost live slot.
        (
            "rows",
            "vec::get(row, k) != indexed_owners::Cleanup<T>::Pending",
            "true",
            "precondition clause 2 of `VecDeque::drop",
        ),
        (
            "columns",
            "deque::item(column, k) != indexed_owners::Cleanup<T>::Pending",
            "true",
            "precondition clause 2 of `Vec::drop",
        ),
    ] {
        let head = format!("fn indexed_owners::{function}<");
        let at = source.find(&head).unwrap();
        let invalid = format!(
            "{}{}",
            &source[..at],
            source[at..].replacen(before, after, 1)
        );
        assert_ne!(source, invalid);
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("the malformed transfer must be refused")
            .report();
        let error = click::languages::rust::names::display_rust_names(&error);
        assert!(error.contains(expected), "{function}: {error}");
        if matches!(function, "rows" | "columns") {
            assert!(
                error.contains("::Pending")
                    && error.contains("vec::get")
                    && error.contains("deque::item"),
                "{function}: {error}"
            );
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: mixed-owner assumption chains and round-trip audit"]
fn charon_indexed_owners_report_nested_callbacks_and_replay_their_guards() {
    let directory = "design/charon-trial/indexed-owners";
    let p = Project::from_fixture(directory);
    let output = Command::new(env!("CARGO_BIN_EXE_click"))
        .args(["verify", "--locked"])
        .arg(p.root.join("items.click"))
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&output.stdout) + String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{report}");
    for (function, methods) in [
        (
            "rows",
            &["VecDeque::drop<", "Vec::drop<", "Box::drop<T>"][..],
        ),
        (
            "columns",
            &["VecDeque::drop<", "Vec::drop<", "Box::drop<T>"][..],
        ),
        (
            "move_front",
            &["VecDeque::pop_front<T>", "Vec::push<T>"][..],
        ),
        (
            "take_middle",
            &["VecDeque::len<", "VecDeque::index_mut::on_expiry<"][..],
        ),
    ] {
        let prefix = format!("assumptions: indexed_owners::{function} ->");
        let line = report
            .lines()
            .find(|line| line.starts_with(&prefix))
            .unwrap_or_else(|| panic!("no assumptions for {function}: {report}"));
        for method in methods {
            assert!(line.contains(method), "{line}");
        }
    }
    let records = check_rust_round_trip(directory, "items.click");
    // Audit records abbreviate long binders. Require both nested
    // quantifiers and the correct outer observation in each direction.
    // The mutations above exercise the guard inside the innermost arm.
    for (function, length, item) in [
        ("rows", "deque::count", "deque::item"),
        ("columns", "vec::len", "vec::get"),
    ] {
        let scope = format!("(in indexed_owners::{function})");
        assert!(
            records.lines().any(|line| {
                line.contains(&scope)
                    && line.contains("forall/implies/forall/")
                    && line.contains(length)
                    && line.contains(item)
            }),
            "{function} has no audited nested cleanup"
        );
    }
}

const OWNED_VARIANTS: &str = include_str!("../design/charon-trial/owned-variants/slot.click");

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust enum payload transfers and negative contracts"]
fn charon_enum_owners_transfer_only_the_active_payload() {
    let p = Project::from_fixture("design/charon-trial/owned-variants");
    fs::write(p.root.join("borrow.click"), OWNED_VARIANTS).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(OWNED_VARIANTS, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    for (function, before, after, expected) in [
        // A folded owner can move without a case split. Its children cannot.
        (
            "drop_result",
            "    match input {",
            "    unfold(Result<Box<T>, Box<E>>(input));\n    match input {",
            "needs a known enum constructor",
        ),
        (
            "drop_result",
            "unfold(Box<E>(e));",
            "unfold(Box<T>(e));",
            "does not match the parameter type",
        ),
        // Neither a library enum nor a crate enum may retain a payload
        // that the opposite constructor already returned.
        (
            "flip",
            "fold(Result<E, T>(result));",
            "fold(Result<T, E>(input));\n            fold(Result<E, T>(result));",
            "missing resource fact",
        ),
        (
            "reverse",
            "fold(owned_variants::Either<B, A>(result));",
            "fold(owned_variants::Either<A, B>(input));\n            fold(owned_variants::Either<B, A>(result));",
            "missing resource fact",
        ),
        (
            "drop_packet",
            "unfold(Box<E>(b));",
            "unfold(Box<E>(a));",
            "does not match the parameter type",
        ),
        // After dropping the first box, the other cannot close the pair.
        // The missing projection should name the original program value.
        (
            "drop_packet",
            "unfold(Box<E>(b));",
            "fold(owned_variants::Packet<T, E>(input));\n            unfold(Box<E>(b));",
            "missing resource fact `Box<T>((input as Pair).1)`",
        ),
    ] {
        let head = format!("fn owned_variants::{function}<");
        let (prefix, rest) = OWNED_VARIANTS.split_once(&head).unwrap();
        let invalid = format!("{prefix}{head}{}", rest.replacen(before, after, 1));
        assert_ne!(invalid, OWNED_VARIANTS);
        let error = verify_rust_proof_after(&invalid, &prepared, &head)
            .expect_err("an inactive, mistyped or spent payload cannot supply ownership");
        let report = error.report();
        let report = click::languages::rust::names::display_rust_names(&report);
        assert!(report.contains(expected), "{function}: {report}");
        assert!(!report.contains("AlgebraicTerm {"), "{function}: {report}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust multiple owning variant certificates"]
fn charon_enum_payload_proofs_expand_and_replay() {
    replay_rust_functions(
        "owned-variants",
        OWNED_VARIANTS,
        &[
            "drop_result",
            "flip",
            "into_inner",
            "reverse",
            "drop_either",
            "drop_packet",
            "drop_word",
            "drop_nested",
            "round_trip",
            "unbox",
            "box_both",
        ],
    );
}

// The value a clause reads at another point needs an origin in the entry
// state: a by-value parameter, `old(*p)`, or a `result` equal to one. The
// clause does not read the value itself, which the call may have dropped.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust optional owner contracts"]
fn charon_a_quantified_owner_read_at_a_point_states_its_origin() {
    let p = Project::from_fixture("design/charon-trial/owned-options");
    let source = OWNED_OPTIONS_SIDECAR;
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    let head = "fn owned_options::forward<U>(slot: Option<U>) -> Option<U> {";
    let with = |definitions: &str, clause: &str| {
        let written = source
            .replacen(head, &format!("{head}\n    ensures {clause};"), 1)
            .replacen(
                "verifying \"slot.rs\";",
                &format!("verifying \"slot.rs\";\n{definitions}"),
                1,
            );
        assert_ne!(written, source);
        verify_rust_proof_after(&written, &prepared, "fn owned_options::forward<")
            .map_err(|error| error.report())
    };
    for clause in [
        "forall (v: U) { slot == Option<U>::Some(v) implies result == Option<U>::Some(old(v)) }",
        "forall (v: U) { old(slot) == Option<U>::Some(v) implies result == Option<U>::Some(old(v)) }",
        // `forward` also states `result == slot`.
        "forall (v: U) { result == Option<U>::Some(v) implies slot == Option<U>::Some(old(v)) }",
        "forall (i: uint32) { i == old(i) }",
    ] {
        with("", clause).unwrap_or_else(|report| panic!("{clause}: {report}"));
    }
    for clause in [
        "forall (v: U) { v == old(v) }",
        "forall (v: U) { v == at(function.entry, v) }",
        "forall (v: U) { v != old(v) implies false }",
        "forall (p: Box<U>) { representation((p as (uint8*)), 0u64, 4u64) == old(representation((p as (uint8*)), 0u64, 4u64)) }",
        "forall (v: Option<U>) { v == old(v) }",
        // The call may drop a value it took, and a new box have its address.
        "forall (v: U) { slot == Option<U>::Some(v) implies v == old(v) }",
        "forall (v: U) { slot == Option<U>::Some(v) implies at(function.exit, v) == old(v) }",
        "forall (v: U) { slot == Option<U>::Some(v) implies old(at(function.exit, v)) == old(v) }",
        "forall (v: U) { slot == Option<U>::Some(v) implies at(function.exit, v == old(v)) }",
        "at(function.exit, forall (v: U) { v == old(v) })",
        "true implies at(function.exit, forall (v: U) { v == old(v) })",
        "forall (i: int32) { at(function.exit, forall (v: U) { v == old(v) }) }",
        "at(function.exit, at(function.exit, forall (v: U) { v == old(v) }))",
        "exists (v: U) { v != old(v) }",
        "forall (v: U) { slot == Option<U>::Some(v) and result == Option<U>::Some(v) implies v == old(v) }",
        "forall (v: U, w: U) { slot == Option<U>::Some(v) and slot == Option<U>::Some(w) implies w == old(v) }",
        "forall (v: U, w: U) { slot == Option<U>::Some(v) and w == v implies w == old(v) }",
        // These premises say nothing of where the value read came from.
        "forall (v: U) { slot != Option<U>::Some(v) implies v == old(v) }",
        "forall (v: U, w: U) { slot == Option<U>::Some(v) implies w == old(w) }",
        "forall (v: U) { slot == Option<U>::Some(v) or true implies v == old(v) }",
        // A quantifier hides the parameter of its name.
        "forall (slot: Option<U>) { slot == old(slot) }",
    ] {
        let report = with("", clause).expect_err(clause);
        assert!(
            report.contains("reads a quantified value at another program point"),
            "{clause}: {report}"
        );
    }

    // At one point a snapshot of a box's bytes is an ordinary read.
    let dispose = "fn owned_options::dispose<T>(slot: Option<Box<T>>) {";
    let snapshot = "representation((p as (uint8*)), 0u64, 4u64)";
    let written = source.replacen(
        dispose,
        &format!("{dispose}\n    ensures forall (p: Box<T>) {{ {snapshot} == {snapshot} }};"),
        1,
    );
    assert_ne!(written, source);
    ProgramVerificationSession::new_program_prepared(&written, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    // Without that clause, `result` may be a value the call made.
    let from_result = source.replacen(
        &format!("{head}\n    ensures result == slot;"),
        &format!(
            "{head}\n    ensures forall (v: U) {{ result == Option<U>::Some(v) implies slot == Option<U>::Some(old(v)) }};"
        ),
        1,
    );
    assert_ne!(from_result, source);
    let report = verify_rust_proof_after(&from_result, &prepared, "fn owned_options::forward<")
        .expect_err("a result of unknown origin")
        .report();
    assert!(report.contains("reads a quantified value"), "{report}");

    // `old(*slot)` is a value the reference borrows. `slot[1]` is a place the
    // call does not hold, which another parameter may write through.
    let take = "    ensures *slot == Option<Box<T>>::None;";
    for (place, accepted) in [("*slot", true), ("slot[1]", false), ("*(slot + 1)", false)] {
        let written = source.replacen(
            take,
            &format!(
                "{take}\n    ensures forall (v: Option<Box<T>>) {{ old({place}) == v implies result == old(v) }};"
            ),
            1,
        );
        assert_ne!(written, source);
        let result = ProgramVerificationSession::new_program_prepared(&written, &prepared);
        let report = result.err().map(|error| error.report()).unwrap_or_default();
        assert_eq!(
            report.contains("reads a quantified value at another program point"),
            !accepted,
            "{place}: {report}"
        );
        assert!(!accepted || report.is_empty(), "{place}: {report}");
    }

    // A predicate cannot hide the read from the contract that calls it.
    with(
        "predicate same<T>(v: T, w: T) { v == w }",
        "forall (v: U) { same(v, v) implies same(v, v) }",
    )
    .unwrap_or_else(|report| panic!("{report}"));
    for definition in [
        "predicate same<T>(v: T) { v == old(v) }",
        "predicate same<T>(v: T) { at(function.entry, v) == v }",
    ] {
        let report = with(definition, "forall (v: U) { same(v) }").expect_err(definition);
        assert!(
            report.contains("predicate `same` reads `v` at another program point"),
            "{definition}: {report}"
        );
    }
    let report = with(
        "predicate all<T>(d: T) { forall (v: Option<T>) { v == old(v) } }",
        "forall (v: U) { all(v) }",
    )
    .expect_err("a quantifier in a predicate");
    assert!(report.contains("predicate `all` reads `v`"), "{report}");
    let report = with(
        "predicate part<T>(d: Option<T>) { match d { Option::None => true, Option::Some(w) => (w == old(w)) } }",
        "forall (v: U) { part(Option<U>::Some(v)) }",
    )
    .expect_err("a part of a predicate's parameter");
    assert!(report.contains("predicate `part` reads `w`"), "{report}");
    let report = with(
        "predicate same<T>(v: Option<T>) { v == old(v) }",
        "forall (v: U) { same(Option<U>::Some(v)) }",
    )
    .expect_err("a payload's owner");
    assert!(report.contains("predicate `same` reads `v`"), "{report}");
    let report = with(
        "predicate same<T>(v: T, w: T) { v == w }",
        "forall (v: U) { same(v, old(v)) }",
    )
    .expect_err("an argument read at entry");
    assert!(report.contains("reads a quantified value"), "{report}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust optional owner contracts"]
fn charon_owned_options_transfer_the_payload_once() {
    let p = Project::from_fixture("design/charon-trial/owned-options");
    let source = OWNED_OPTIONS_SIDECAR;
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(source, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));

    // A mutable reference grants the slot and the active payload. Writing
    // just the storage permission opts out of that second grant.
    let take = include_str!("fixtures/rust-verification/owned_option_take.click");
    let head = "fn owned_options::take";
    verify_rust_proof_after(take, &prepared, head)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    let storage_only = take.replace("    ensures result", "    owns *slot;\n    ensures result");
    let error = verify_rust_proof_after(&storage_only, &prepared, head)
        .expect_err("owning the slot alone cannot supply the returned payload");
    let report = click::languages::rust::names::display_rust_names(&error.report()).into_owned();
    assert!(
        report.contains("produces Option<Box<T>>(result)"),
        "{report}"
    );

    for (before, after, function) in [
        // Moving ownership into Some cannot leave another T with the caller.
        (
            "    produces Option<Box<T>>(result);",
            "    owns T(x);\n    produces Option<Box<T>>(result);",
            "full",
        ),
        // The result is the only owner of T after two takes.
        (
            "fn owned_options::round_trip<T>(x: T) -> T {",
            "fn owned_options::round_trip<T>(x: T) -> T {\n    owns T(x);\n    produces T(result);",
            "round_trip",
        ),
        // An abstract option can be instantiated with a box. Forwarding it
        // cannot both retain and return the same resource.
        (
            "fn owned_options::forward<U>(slot: Option<U>) -> Option<U> {",
            "fn owned_options::forward<U>(slot: Option<U>) -> Option<U> {\n    owns Option<U>(slot);\n    produces Option<U>(result);",
            "forward",
        ),
        // Unwrap moves a payload. The caller cannot keep ownership of
        // the enclosing option on top of the box it receives.
        (
            "fn owned_options::extract<T>(slot: Option<Box<T>>) -> Box<T> {",
            "fn owned_options::extract<T>(slot: Option<Box<T>>) -> Box<T> {\n    owns Option<Box<T>>(slot);",
            "extract",
        ),
        ("    requires slot != Option<Box<T>>::None;", "", "extract"),
        (
            "    consumes Box<T>(fallback);",
            "    owns Box<T>(fallback);",
            "or_default",
        ),
        (
            "    requires exists (v: T) { input == Result<T, u32>::Ok(v) };",
            "",
            "extract_ok",
        ),
        // The Some arm drops the allocation and cannot also return it.
        (
            "fn owned_options::discard<T>(slot: Option<Box<T>>) {",
            "fn owned_options::discard<T>(slot: Option<Box<T>>) {\n    owns Option<Box<T>>(slot);",
            "discard",
        ),
        // The empty constructor really returns the empty variant.
        (
            "    ensures result == Option<Box<T>>::None;",
            "    ensures result != Option<Box<T>>::None;",
            "empty",
        ),
        (
            "    ensures *slot == Option<Box<T>>::None;",
            "    ensures *slot == old(*slot);",
            "take",
        ),
    ] {
        let invalid = source.replacen(before, after, 1);
        assert_ne!(source, invalid);
        let error = verify_rust_proof_after(
            &invalid,
            &prepared,
            &format!("fn owned_options::{function}"),
        )
        .expect_err("an invalid optional ownership contract must be refused");
        let report =
            click::languages::rust::names::display_rust_names(&error.report()).into_owned();
        assert!(
            report.contains(&format!("owned_options::{function}")),
            "{report}"
        );
    }

    // A constructor must have the type the resource declares.
    let wrong_index = source.replace(
        "fold(Option<Box<T>>(Option<Box<T>>::Some(ptr)));",
        "fold(Option<Box<T>>(Option<Box<u32>>::Some(ptr)));",
    );
    let error = verify_rust_proof_after(&wrong_index, &prepared, "fn owned_options::direct<")
        .expect_err("a mismatched enum type cannot supply an owning resource");
    assert!(
        error
            .report()
            .contains("constructor does not match the resource's enum type"),
        "{}",
        error.report()
    );

    // An explicit output with no input grants no authority to unfold the
    // argument. The diagnostic must name the source slot and its type.
    let no_input = source.replacen(
        "fn owned_options::discard<T>(slot: Option<Box<T>>) {",
        "fn owned_options::discard<T>(slot: Option<Box<T>>) {\n    produces Option<Box<T>>(slot);",
        1,
    );
    let error = verify_rust_proof_after(&no_input, &prepared, "fn owned_options::discard<")
        .expect_err("the caller must supply the option resource");
    let report = click::languages::rust::names::display_rust_names(&error.report()).into_owned();
    assert!(report.contains("unfold(Option<Box<T>>(slot))"), "{report}");
    assert!(report.contains("owns Option<Box<T>>(slot)"), "{report}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: quantified Rust option payloads"]
fn charon_owned_option_proof_binders_keep_the_program_type() {
    // The payload has the same type inside a constructor, as an opened
    // witness, and as the argument of a universal fact.
    let source = r#"verifying "slot.rs";
fn owned_options::forward<U>(slot: Option<U>) -> Option<U> {
    requires exists (x: U) { slot == Option<U>::Some(x) };
    ensures exists (x: U) { result == Option<U>::Some(x) and slot == Option<U>::Some(x) };
} by {
    let payload = obtain(exists (x: U) { slot == Option<U>::Some(x) });
    have slot == Option<U>::Some(payload);
    step_until(function.exit);
    have forall (x: U) { slot == Option<U>::Some(x) implies result == Option<U>::Some(x) } by {
        intro(v) {
            intro() {
                have result == Option<U>::Some(v);
            }
        }
    }
    instantiate(forall (x: U) { slot == Option<U>::Some(x) implies result == Option<U>::Some(x) }, payload);
    have exists (x: U) { result == Option<U>::Some(x) and slot == Option<U>::Some(x) } by {
        witness(payload);
    }
}
"#;
    let p = Project::from_fixture("design/charon-trial/owned-options");
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    verify_and_replay_rust_contract(
        source,
        &prepared,
        "and slot == Option<U>::Some(x) };\n} ‸by {",
    );
    for (before, after) in [
        ("}, payload);", "}, 0u32);"),
        ("witness(payload);", "witness(0u32);"),
    ] {
        let invalid = source.replace(before, after);
        let error = verify_rust_proof_after(&invalid, &prepared, "fn owned_options::forward")
            .expect_err("a u32 cannot stand in for an arbitrary U");
        assert!(
            error.report().contains("expected a value of `U`"),
            "{}",
            error.report()
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust optional owner certificates"]
fn charon_owned_option_proofs_expand_and_replay() {
    // Full's certificate names the abstract pointer in both the
    // existential binder and the logical Option constructor.
    replay_owned_options(&[
        "full",
        "discard",
        "take",
        "round_trip",
        "nested",
        "owner_trip",
    ]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust enum method certificates"]
fn charon_owned_option_methods_expand_and_replay() {
    replay_owned_options(&["dispose", "direct", "or_default", "drop_result", "box_some"]);

    // In isolation only the enum names its nested owner. Expansion
    // mentions Box<T> directly, which must leave the derived declarations
    // in the same order for the retained verification session.
    let start = OWNED_OPTIONS_SIDECAR
        .find("fn owned_options::unbox_some")
        .unwrap();
    let contract = OWNED_OPTIONS_SIDECAR[start..].split_once("\n}").unwrap().0;
    let source = format!("verifying \"slot.rs\";\n{contract}\n}}\n");
    let p = Project::from_fixture("design/charon-trial/owned-options");
    fs::write(p.root.join("borrow.click"), &source).unwrap();
    verify_and_replay_rust_contract_at(&source, &p.prepared().unwrap(), "};\n‸}", "\n} ‸by {");
}

#[cfg(not(feature = "fast-gate"))]
fn replay_owned_options(functions: &[&str]) {
    replay_rust_functions("owned-options", OWNED_OPTIONS_SIDECAR, functions);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust vector certificates"]
fn charon_vector_proofs_expand_and_replay() {
    replay_rust_functions("vec-values", VEC_VALUE_SIDECAR, &["append"]);
    let prepared = replay_rust_functions(
        "owned-vectors",
        OWNED_VECTORS,
        &[
            "append",
            "remove",
            "round_trip",
            "nested",
            "boxed",
            "owners",
            "pop_wrap",
            "discard",
            "move_one",
        ],
    );
    // Expanding a single claim attaches its proof to the clause. The
    // Marker instance must get the claim alone, just as for grouped proofs.
    verify_and_replay_rust_contract(
        OWNED_VECTORS,
        &prepared,
        "fn owned_vectors::twice<C: Copy>(x: C) -> usize {\n    ‸ensures result == 2u64",
    );
}

#[cfg(not(feature = "fast-gate"))]
fn replay_rust_functions(
    fixture: &str,
    source: &str,
    functions: &[&str],
) -> click::languages::rust::PreparedRustImport {
    let p = Project::from_fixture(&format!("design/charon-trial/{fixture}"));
    let module = fixture.replace('-', "_");
    fs::write(p.root.join("borrow.click"), source).unwrap();
    let prepared = p.prepared().unwrap();
    let inputs = click::surface::ProgramInputs::program(&prepared);
    for &function in functions {
        let declaration = format!("fn {module}::{function}");
        let start = source.find(&declaration).unwrap();
        let end = start + source[start..].find("\n}").unwrap() + 2;
        let contract = &source[start..end];
        let location = if source[end..].starts_with(" by {") {
            format!("{contract} ‸by {{")
        } else {
            // The clause selects either its own proof or the implicit
            // group that proves it. An empty body-safety contract has
            // no clause, so select its group at the closing brace.
            let at = contract.find("ensures ").unwrap_or(contract.len() - 1);
            format!("{}‸{}", &contract[..at], &contract[at..])
        };
        let claim = claims::claim_prepared(source, &prepared, &location);
        let expanded = click::surface::expand_program_prepared_claim_source_by_label(
            source, &prepared, &claim,
        )
        .unwrap_or_else(|error| panic!("{function}: {}", error.report()));
        // A single postcondition gains a proof on the clause itself,
        // whereas a grouped proof moves from the closing brace to by.
        let rewritten =
            click::surface::claim_in_rewritten_source(None, source, &expanded, &inputs, &claim)
                .unwrap_or_else(|error| panic!("{function}: {}", error.report()));
        let claim = rewritten.as_str();
        click::surface::without_proof_search_for_claim(claim, || {
            let at = click::surface::tactic_source_position(&expanded, &inputs, claim, 0)
                .map_err(|error| error.report())?;
            click::surface::verify_sources_at(&expanded, &inputs, at.line, at.column)
                .map_err(|error| error.report())
        })
        .unwrap_or_else(|error| panic!("{function}: {error}"));
    }
    prepared
}

const OWNED_GENERICS_SIDECAR: &str =
    include_str!("../design/charon-trial/owned-generics/owned.click");

/// Verify the fixture and replay the rewritten proof in the same session,
/// with the original verified contracts of all its callees.
#[cfg(not(feature = "fast-gate"))]
fn verify_and_replay_rust_contract(
    source: &str,
    prepared: &click::languages::rust::PreparedRustImport,
    site: &str,
) {
    verify_and_replay_rust_contract_at(source, prepared, site, site);
}

#[cfg(not(feature = "fast-gate"))]
fn verify_and_replay_rust_contract_at(
    source: &str,
    prepared: &click::languages::rust::PreparedRustImport,
    site: &str,
    expanded_site: &str,
) {
    let claim = claims::claim_prepared(source, prepared, site);
    let expanded =
        click::surface::expand_program_prepared_claim_source_by_label(source, prepared, &claim)
            .unwrap_or_else(|error| panic!("{}", error.report()));
    assert!(
        !["Box_A", "Option_A", "Result_A", "__rust_q_", "__rust_copy_"]
            .iter()
            .any(|name| expanded.contains(name)),
        "expanded proof exposed importer names: {expanded}"
    );
    let claim = claims::claim_prepared(&expanded, prepared, expanded_site);
    let (line, column) = claims::position(&expanded, expanded_site);
    // Claim discovery and expansion use their own kernel state. Retain
    // the original contracts only after those operations have finished.
    let (session, _) = ProgramVerificationSession::new_program_prepared(source, prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    click::surface::without_proof_search_for_claim(&claim, || {
        session
            .verify_at_prepared(&expanded, line, column)
            .map_err(|error| error.report())
    })
    .unwrap_or_else(|error| panic!("{error}"));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: two prepared sidecars, 5.9s with resource checks"]
fn charon_predicates_use_copy_evidence_only_from_their_own_binder() {
    let project = Project::from_fixture("design/charon-trial/owned-generics");
    fs::write(project.root.join("borrow.click"), OWNED_GENERICS_SIDECAR).unwrap();
    let prepared = project.prepared().unwrap();
    // The same compiler evidence applies to calls of ordinary bounded
    // predicates. Each T here denotes the parameter of its own declaration.
    let bounded = OWNED_GENERICS_SIDECAR
        .replace(
            "import click::separation;",
            "import click::separation;\npredicate valid<X: Copy>(x: X) { true }",
        )
        .replace(
            "fn owned_generics::duplicate<T: Copy>(x: T, out: &mut T) -> T {",
            "fn owned_generics::duplicate<T: Copy>(x: T, out: &mut T) -> T { requires valid<T>(x);",
        );
    assert!(bounded.contains("requires valid<T>(x);"));
    ProgramVerificationSession::new_program_prepared(&bounded, &prepared)
        .unwrap_or_else(|error| panic!("{error}"));
    let unbounded = bounded.replace(
        "fn owned_generics::discard<T>(x: T) {",
        "fn owned_generics::discard<T>(x: T) { requires valid<T>(x);",
    );
    let error = ProgramVerificationSession::new_program_prepared(&unbounded, &prepared)
        .err()
        .expect("discard has no Copy bound");
    assert!(error.report().contains("T: Copy"), "{error}");
}

// The source contains both duplicate<T: Copy> and discard<T>. Neither
// the other function nor a concrete owner may borrow duplicate's evidence.
#[test]
fn charon_resource_bounds_are_local_to_the_binder() {
    let project = Project::from_fixture("design/charon-trial/owned-generics");
    fs::write(project.root.join("borrow.click"), OWNED_GENERICS_SIDECAR).unwrap();
    let prepared = project.prepared().unwrap();
    for (bound, argument) in [
        ("Copy", "T"),
        ("TrivialDrop", "T"),
        ("TrivialDrop", "Option<Box<u32>>"),
    ] {
        let source = format!(
            "verifying \"owned.rs\";\nabstract resource marker<X: {bound}>();\n\
             fn owned_generics::discard<T>(x: T) {{ views marker<{argument}>(); }}"
        );
        let error = ProgramVerificationSession::new_program_prepared(&source, &prepared)
            .err()
            .expect("an unbounded parameter or owner cannot satisfy the resource bound");
        let message = error.report();
        assert!(
            message.contains(&format!("resource `marker` requires `{argument}: {bound}`")),
            "{message}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: scoped type parameters and checked expansion"]
fn charon_copy_bound_is_local_to_the_binder() {
    let p = Project::from_fixture("design/charon-trial/owned-generics");
    fs::write(p.root.join("borrow.click"), OWNED_GENERICS_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    verify_and_replay_rust_contract(
        OWNED_GENERICS_SIDECAR,
        &prepared,
        "fn owned_generics::through_box<T: Copy>(x: T) -> Box<T> {\n    produces Box<T>(result);\n    ‸ensures *result == x;",
    );
    // The renamed controls have identical ownership and use the same
    // Rust declarations and sidecar, with only the type names changed.
    for (bounded, owning, value) in [
        ("C", "T", "x"),
        ("T", "U", "x"),
        ("T", "T", "x"),
        ("T", "T", "T"),
        ("T", "__rust_copy_1_T", "x"),
    ] {
        let copy = format!(
            "pub fn duplicate<{bounded}: Copy>({value}: {bounded}, out: &mut {bounded}) -> {bounded} {{ *out = {value}; {value} }}"
        );
        let discard = format!("pub fn discard<{owning}>(x: {owning}) {{ let _ = x; }}");
        let project = Project::isolated(&format!("{copy}\n{discard}"));
        fs::write(
            project.project_file(),
            r#"{"units":{"borrow":{"language":"rust","sources":{"borrow.rs":{}},
                "crate":{"name":"borrow","edition":"2021","features":[],
                "roots":["borrow::duplicate","borrow::discard"],"files":["borrow.rs"]}}}}"#,
        )
        .unwrap();
        let source = format!(
            "verifying \"borrow.rs\";\nfn borrow::duplicate<{bounded}: Copy>({value}: {bounded}, out: &mut {bounded}) -> {bounded} {{ owns *out; ensures result == {value}; ensures *out == {value}; }}\nfn borrow::discard<{owning}>(x: {owning}) {{}}"
        );
        fs::write(project.root.join("borrow.click"), &source).unwrap();
        project.refresh().unwrap();
        ProgramVerificationSession::new_program_prepared(&source, project.prepared().unwrap())
            .unwrap_or_else(|error| panic!("{}", error.report()));
        if owning == "__rust_copy_1_T" {
            let invalid = source.replace(
                "(x: __rust_copy_1_T) {}",
                "(x: __rust_copy_1_T) { owns __rust_copy_1_T(x); }",
            );
            fs::write(project.root.join("borrow.click"), invalid).unwrap();
            let result = project.cli(&["verify"]);
            let error = String::from_utf8_lossy(&result.stderr);
            assert!(
                !result.status.success() && error.contains("owns __rust_copy_1_T(x)"),
                "{error}"
            );
        }
    }
    let error = Project::new(
        "pub fn duplicate<T: Copy>(x: T) -> T { x }
        pub fn discard<T>(x: T) { drop(x); drop(x); }",
    )
    .refresh()
    .unwrap_err();
    assert!(error.contains("use of moved value"), "{error}");
}

// A value of an unbounded type parameter owns `T(x)`: `boxed` consumes it
// from its caller and the box it returns holds it, and `unboxed` moves it
// back out of a box it owns. At `u32` it is nothing.
// Dropping a value of `T`, or the value in a box, is the abstract drop
// `mem::drop<T>`, which consumes `T(x)`: a box of a box frees both.
// A contract that also keeps `T(x)` for the caller is refused even beside
// `duplicate<T: Copy>`, which can store x and return x.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust owned generics fixture"]
fn charon_owned_generics_move_what_a_value_owns() {
    let p = Project::from_fixture("design/charon-trial/owned-generics");
    let verify = |sidecar: &str| {
        fs::write(p.root.join("borrow.click"), sidecar).unwrap();
        let output = p.cli(&["verify"]);
        (
            output.status.success(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            ),
        )
    };
    fs::write(p.root.join("borrow.click"), OWNED_GENERICS_SIDECAR).unwrap();
    // The inner box is already in the return place during cleanup.
    // Its resource argument must have a source expression in the proof.
    verify_and_replay_rust_contract(
        OWNED_GENERICS_SIDECAR,
        &p.prepared().unwrap(),
        "ensures result == old(*b);\n} ‸by {",
    );
    let (verified, output) = verify(OWNED_GENERICS_SIDECAR);
    assert!(verified, "{output}");
    let produced = "    produces Box<T>(result);\n";
    assert!(OWNED_GENERICS_SIDECAR.contains(produced));
    let (verified, output) = verify(&OWNED_GENERICS_SIDECAR.replacen(
        produced,
        "    produces Box<T>(result);\n    produces T(x);\n",
        1,
    ));
    assert!(
        !verified && output.contains("owned_generics::boxed"),
        "a box and its caller cannot both own what `x` owns: {output}"
    );
    let consumed = "    consumes Box<T>(b);\n";
    assert!(OWNED_GENERICS_SIDECAR.contains(consumed));
    // The signature supplies the same resources in the generic definition
    // and every specialization, including the box of a box.
    let inferred = OWNED_GENERICS_SIDECAR
        .replace(consumed, "")
        .replace(produced, "");
    let (verified, output) = verify(&inferred);
    assert!(
        verified,
        "implicit ownership should match explicit ownership: {output}"
    );
    // A written view replaces the default transfer, so it cannot free.
    let (verified, output) =
        verify(&OWNED_GENERICS_SIDECAR.replacen(consumed, "    views Box<T>(b);\n", 1));
    assert!(
        !verified && output.contains("owned_generics::unboxed"),
        "`unboxed` cannot move out of and free a box it does not own: {output}"
    );
    let (before, bounded) =
        OWNED_GENERICS_SIDECAR.split_at(OWNED_GENERICS_SIDECAR.find("// Copying a T").unwrap());
    let (header, owning) = before.split_at(before.find("// A value of").unwrap());
    let reversed = format!("{header}{bounded}\n{owning}");
    let (verified, output) = verify(&reversed);
    assert!(verified, "{output}");
    let (verified, output) = verify(&reversed.replace(
        "fn owned_generics::discard<T>(x: T) {",
        "fn owned_generics::discard<T>(x: T) { owns T(x);",
    ));
    assert!(
        !verified && output.contains("owned_generics::discard"),
        "{output}"
    );
    // `==` on two boxes compares the values in them: `wrap`'s
    // `*result == b` holds the inner `u32` too, so its opposite fails.
    let wrapped = "    ensures *result == b;\n";
    assert!(OWNED_GENERICS_SIDECAR.contains(wrapped));
    let (verified, output) = verify(&OWNED_GENERICS_SIDECAR.replacen(
        wrapped,
        "    ensures *result == b;\n    ensures **result != old(*b);\n",
        1,
    ));
    assert!(
        !verified && output.contains("owned_generics::wrap"),
        "a box of a box keeps the inner `u32`: {output}"
    );
    // A drop consumes what the value owns: `discard_box` drops `*b` by the
    // abstract drop, `mem::drop<T>`, so it cannot also hand `T(*b)` back.
    let dropped = "    consumes Box<T>(b);\n}\n\nfn owned_generics::discard_nested";
    assert!(OWNED_GENERICS_SIDECAR.contains(dropped));
    let (verified, output) = verify(&OWNED_GENERICS_SIDECAR.replacen(
        dropped,
        "    consumes Box<T>(b);\n    produces T(old(*b));\n}\n\nfn owned_generics::discard_nested",
        1,
    ));
    assert!(
        !verified && output.contains("owned_generics::discard_box") && !output.contains("panicked"),
        "the abstract drop consumes `T(*b)`: {output}"
    );
    // Dropping a `Wrap<T>` consumes what it owns, `T(w.value)`, so
    // `discard_wrap` cannot also hand it back.
    let wrapped = "fn owned_generics::discard_wrap<T>(w: owned_generics::Wrap<T>) {";
    assert!(OWNED_GENERICS_SIDECAR.contains(wrapped));
    let (verified, output) = verify(&OWNED_GENERICS_SIDECAR.replacen(
        wrapped,
        "fn owned_generics::discard_wrap<T>(w: owned_generics::Wrap<T>) {\n    \
         consumes owned_generics::Wrap<T>(w);\n    produces T(old(w.value));",
        1,
    ));
    assert!(
        !verified
            && output.contains("owned_generics::discard_wrap")
            && output.contains("missing resource fact")
            && !output.contains("panicked"),
        "dropping a `Wrap<T>` consumes `T(w.value)`: {output}"
    );
}

const BORROWED_BOX_SIDECAR: &str =
    include_str!("../design/charon-trial/borrowed-boxes/borrowed.click");

// A reference to a box points at the box's address: a sidecar reads the
// struct the box holds as `b.value`, a callee reads and writes it through
// `&Box<R>` and `&mut Box<R>`, and a caller lends its own box. A reference
// to an option of a box points at the enum slot. Replacing its contents
// drops the old box exactly when the previous variant was `Some`.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Rust box borrow fixture"]
fn charon_borrowed_boxes_read_and_write_through_the_box() {
    let p = Project::from_fixture("design/charon-trial/borrowed-boxes");
    fs::write(p.root.join("borrow.click"), BORROWED_BOX_SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(BORROWED_BOX_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        (
            "    ensures result == b.value;",
            "    ensures result == b.value + 1u32;",
            "ensures result == b.value + 1u32;",
        ),
        (
            "    ensures b.value == old(b.value) + 1u32;",
            "    ensures b.value == old(b.value) + 2u32;",
            "ensures b.value == old(b.value) + 2u32;",
        ),
        (
            "    ensures result == x + 1u32;",
            "    ensures result == x;",
            "fn borrowed_boxes::owner(x: u32) -> u32 {\n    requires x < 100u32;\n    ‸ensures result == x;",
        ),
        (
            "    ensures *o == Option<Box<borrowed_boxes::Cell>>::None;",
            "    ensures *o != Option<Box<borrowed_boxes::Cell>>::None;",
            "fn borrowed_boxes::clear(o: &mut Option<Box<borrowed_boxes::Cell>>) {\n    owns *o;\n    consumes Option<Box<borrowed_boxes::Cell>>(*o);\n    ‸ensures *o != Option<Box<borrowed_boxes::Cell>>::None;",
        ),
        (
            "    ensures (match *o { Option::Some(b) => b.value, Option::None => 0u32 }) == x;",
            "    ensures (match *o { Option::Some(b) => b.value, Option::None => 0u32 }) == x + 1u32;",
            "ensures (match *o { Option::Some(b) => b.value, Option::None => 0u32 }) == x + 1u32;",
        ),
    ] {
        assert!(BORROWED_BOX_SIDECAR.contains(before), "{before}");
        let invalid = BORROWED_BOX_SIDECAR.replacen(before, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("a claim the borrowed-box program does not meet must fail");
        let rendered = format!("{error:?} {error}");
        let rendered = click::languages::rust::names::display_rust_names(&rendered);
        let expected = claims::named_in_failure(&invalid, &prepared, expected);
        assert!(rendered.contains(&expected), "{rendered}");
    }
    // `clear` frees the box it held: it must consume the option's resource.
    let kept = BORROWED_BOX_SIDECAR.replacen(
        "    owns *o;\n    consumes Option<Box<borrowed_boxes::Cell>>(*o);\n    ensures *o == Option",
        "    owns *o;\n    ensures *o == Option",
        1,
    );
    assert_ne!(kept, BORROWED_BOX_SIDECAR);
    assert!(
        ProgramVerificationSession::new_program_prepared(&kept, &prepared).is_err(),
        "a free of a box the callee does not own must be refused"
    );
    // `bump` writes the field: viewing it is not enough.
    let viewed = BORROWED_BOX_SIDECAR.replacen("    owns b.value;", "    views b.value;", 1);
    assert!(
        ProgramVerificationSession::new_program_prepared(&viewed, &prepared).is_err(),
        "a write through a viewed field must be refused"
    );
}

#[cfg(not(feature = "fast-gate"))]
/// This is the contract `examples/rust-field-borrow` states for the free
/// function `Guard_drop(struct Guard* self)`.
#[test]
#[ignore = "nightly: 6s in the parallel gate"]
fn rust_sidecar_impl_blocks_verify() {
    let p = Project::new(FIELD_BORROW_GUARD_SOURCE);
    let sidecar = include_str!("fixtures/rust-verification/impl_blocks.click");
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace(
                "ensures *self.slot == old(self.saved);",
                "ensures *self.slot == old(self.saved) + 1;"
            ),
            &prepared
        )
        .is_err()
    );
    assert_cli(&p, &["verify"]);
    // The tools address a method by the function it is.
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures self.slot == old(self.slot);"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}

#[cfg(not(feature = "fast-gate"))]
/// A slice parameter in a Rust signature is one name: `bytes.len()` is its
/// length. The fixture exercises the contracts from `examples/rust-slices`.
#[test]
#[ignore = "nightly: 5s in the parallel gate"]
fn rust_sidecar_slices_in_rust_syntax_verify() {
    let p = Project::new(SLICES_SOURCE);
    let sidecar = include_str!("fixtures/rust-verification/slices.click");
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    // A read past the stated length is still refused.
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace(
                "requires index < bytes.len();",
                "requires index <= bytes.len();"
            ),
            &prepared
        )
        .is_err()
    );
    assert_cli(&p, &["verify"]);
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures result == bytes[index];"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}

#[cfg(not(feature = "fast-gate"))]
/// `&mut T` and `&T` parameters in a Rust signature. The contract names a
/// referent `*value` and a field `parent.left`; these are the contracts
/// `examples/basic-rust` states in C shape.
#[test]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_sidecar_references_in_rust_syntax_verify() {
    let p = Project::new(SOURCE);
    let sidecar = include_str!("fixtures/rust-verification/references.click");
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let (_, verified) =
        ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    assert_eq!(verified.len(), 12);
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("ensures *value == 8;", "ensures *value == 9;"),
            &prepared
        )
        .is_err()
    );
    // A written clause states the parameter's authority in place of the
    // derived one, and a store through the reference needs `owns`, not
    // `views`.
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace(
                "fn set_seven(value: &mut i32) {",
                "fn set_seven(value: &mut i32) {\n    views *value;"
            ),
            &prepared
        )
        .is_err()
    );
    assert_cli(&p, &["verify"]);
}

#[cfg(not(feature = "fast-gate"))]
/// A Rust sidecar states signatures as Rust does and casts with `as`. The
/// contracts are the ones `examples/rust-unsigned` states in C shape.
#[test]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_sidecar_signatures_in_rust_syntax_verify() {
    let p = Project::new(UNSIGNED_SOURCE);
    let sidecar = include_str!("fixtures/rust-verification/fn_signatures.click");
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let (_, verified) =
        ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    assert_eq!(verified.len(), 3);
    // The signature is still checked against the imported function.
    let error = ProgramVerificationSession::new_program_prepared(
        &sidecar.replace("byte: u8", "byte: u32"),
        &prepared,
    )
    .err()
    .expect("the sidecar states another parameter type");
    assert!(error.message().contains("add_byte"), "{}", error.message());
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("value * 3u32", "value * 4u32"),
            &prepared
        )
        .is_err()
    );
    assert_cli(&p, &["verify"]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 23 s, over the gate's per-test budget (2026-10-06)"]
fn rust_unsigned_panic_paths_are_rejected() {
    for (ty, expression, precondition) in [
        ("u32", "x + 1", "x == 4294967295u32"),
        ("u8", "x + 1", "x == 255"),
        ("u32", "x - 1", "x == 0"),
        ("u8", "x - 1", "x == 0"),
        ("u32", "x * 2", "x == 4294967295u32"),
        ("u8", "x * 2", "x == 255"),
        ("u32", "1 / x", "x == 0"),
        ("u8", "1 % x", "x == 0"),
        ("u32", "1 << x", "x == 32"),
        ("u8", "1 >> x", "x == 8"),
    ] {
        let p = Project::new(&format!("pub fn bad(x:{ty})->{ty} {{ {expression} }}"));
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        let sidecar = format!(
            "verifying \"borrow.rs\"; fn bad(x: {ty}) -> {ty} {{ requires {precondition}; ensures result == result; }}"
        );
        assert!(
            ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).is_err(),
            "accepted {expression} at {precondition}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 13 s, over the gate's per-test budget (2026-10-06)"]
fn rust_unsigned_nested_checks_and_short_circuit_preserve_panics() {
    for (expression, rust_type, valid) in [
        ("(x + 1) as u8", "u8", false),
        ("false && x + 1 > 0", "bool", true),
        ("true || x + 1 > 0", "bool", true),
        ("true && x + 1 > 0", "bool", false),
        ("false || x + 1 > 0", "bool", false),
    ] {
        let p = Project::new(&format!(
            "pub fn check(x:u32)->{rust_type} {{ {expression} }}"
        ));
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        let sidecar = format!(
            "verifying \"borrow.rs\"; fn check(x: u32) -> {rust_type} {{ requires x == 4294967295u32; ensures result == result; }}"
        );
        let result = ProgramVerificationSession::new_program_prepared(&sidecar, &prepared);
        assert_eq!(result.is_ok(), valid, "{expression}: {:?}", result.err());
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn rust_unsigned_casts_bitwise_and_assignments_verify() {
    let p = Project::new(
        "pub fn bits(mut x:u8)->u8 { x ^= 255; x &= 254; x |= 1; !x } pub fn narrow(x:i32)->u8 { x as u8 } pub fn signed(x:u32)->i32 { x as i32 } pub fn shift(x:u32, n:i32)->u32 { x >> n } pub fn byte_count(x:u32, n:u8)->u32 { x << n }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\";
fn bits(x: u8) -> u8 { requires x == 128; ensures result == 128; }
fn narrow(x: i32) -> u8 { requires x == -1; ensures result == 255; }
fn signed(x: u32) -> i32 { requires x == 4294967295u32; ensures result == -1; }
fn shift(x: u32, n: i32) -> u32 { requires x == 4294967295u32; requires n == 31; ensures result == 1u32; }
fn byte_count(x: u32, n: u8) -> u32 { requires n < 32u32; ensures result == (x << n as i32); }";
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("n == 31", "n == -1"),
            &prepared
        )
        .is_err()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn rust_unsigned_references_and_byte_field_layout_verify() {
    let p = Project::new(
        "pub struct Pair { pub byte:u8, pub word:u32 } pub fn write(p:&mut u8, q:&mut u32) { *p = 255; *q = 4294967295; } pub fn field(p:&mut Pair) { p.byte = 7; }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\";
fn write(p: &mut u8, q: &mut u32) { owns *p; owns *q; ensures *p == 255; ensures *q == 4294967295u32; }
fn field(p: &mut Pair) { owns p.byte; owns p.word; ensures p.byte == 7; ensures p.word == old(p.word); }";
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
}

#[cfg(not(feature = "fast-gate"))]
const SLICES_SOURCE: &str = include_str!("../examples/rust-slices/bytes.rs");
#[cfg(not(feature = "fast-gate"))]
const SLICES_SIDECAR: &str = include_str!("../examples/rust-slices/bytes.click");

/// Arithmetic on a Rust pointer local keeps its C meaning under Integer
/// specification arithmetic, as arithmetic on a pointer parameter does:
/// `right.as_ptr() == left.as_ptr() + mid` is pointer arithmetic on the
/// split's two halves.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.9s in the parallel gate"]
fn a_rust_pointer_local_keeps_its_c_meaning_in_arithmetic() {
    let p = gate_fixtures::project("split", include_str!("../examples/rust-split-at/split.rs"));
    let sidecar = "verifying \"borrow.rs\";\n\
fn right_length(bytes: &[u8], mid: usize) -> usize {\n\
    requires mid <= bytes.len();\n\
    ensures result == bytes.len() - mid;\n\
} by { step_until(assignment(right, 0).entry); step(); have right.as_ptr() == bytes.as_ptr() + mid; have right.as_ptr() == left.as_ptr() + mid; step_until(function.exit); close(); }\n";
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.2s in the parallel gate"]
fn rust_split_at_metadata_and_reads_verify() {
    let p = gate_fixtures::project("split", include_str!("../examples/rust-split-at/split.rs"));
    let sidecar =
        include_str!("../examples/rust-split-at/split.click").replace("split.rs", "borrow.rs");
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    let claim = &claims::claim_prepared(&sidecar, &prepared, "ensures result == bytes[mid];");
    let expanded =
        click::surface::expand_program_prepared_claim_source_by_label(&sidecar, &prepared, claim)
            .unwrap_or_else(|error| panic!("{}", error.report()));
    assert!(!expanded.contains("__rust_checked_"), "{expanded}");
    // Expansion can insert imports above the selected proof.
    let claim = &claims::claim_prepared(&expanded, &prepared, "ensures result == bytes[mid]");
    click::surface::without_implicit_solve_for_claim(claim, || {
        ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
            .map(|_| ())
            .map_err(|error| error.report())
    })
    .unwrap();
    // The split calls the library's `slice::split_at<u8>` contract.
    assert!(
        prepared
            .export()
            .functions
            .iter()
            .any(|f| f.external && f.core_method.as_deref() == Some("slice::split_at"))
    );
    for incorrect in [
        sidecar.replace("ensures result == mid;", "ensures result == 0u64;"),
        sidecar.replace(
            "ensures result == bytes.len() - mid;",
            "ensures result == mid;",
        ),
        sidecar.replace(
            "ensures result == bytes[mid];",
            "ensures result == bytes[0];",
        ),
        sidecar.replace("views bytes[0..bytes.len()];", "views bytes[0..0];"),
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(&incorrect, &prepared).is_err());
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: refreshes a Charon capture"]
fn rust_unnamed_scalar_storage_has_no_generated_name_in_proofs() {
    let p = Project::new(
        "pub fn front(bytes: &[u8]) -> usize {
             let (front, tail) = bytes.split_at(bytes.len() - bytes.len() % 4);
             let __rust_mir_17 = tail.len();
             front.len() + __rust_mir_17
         }
         pub fn first_len(bytes: &[u8]) -> usize {
             let halves = bytes.split_at(2);
             halves.0.len()
         }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let encoded = serde_json::to_value(prepared.export()).unwrap();
    let decoded: click::languages::rust::schema::RustExport =
        serde_json::from_value(encoded.clone()).unwrap();
    assert_eq!(serde_json::to_value(decoded).unwrap(), encoded);
    let mir = prepared
        .export()
        .functions
        .iter()
        .find(|function| function.name == "front")
        .unwrap()
        .mir
        .as_ref()
        .unwrap();
    let unnamed_scalars: Vec<_> = mir
        .locals
        .iter()
        .filter(|local| local.value_type.is_scalar() && mir.unnamed_locals.contains(&local.name))
        .collect();
    assert!(!unnamed_scalars.is_empty());
    for local in unnamed_scalars {
        assert!(matches!(
            local.name,
            click::languages::rust::schema::MirLocalId::Compiler(_)
        ));
    }
    assert!(
        !mir.unnamed_locals
            .iter()
            .any(|local| local == "__rust_mir_17")
    );
    let sidecar = r#"verifying "borrow.rs";
fn front(bytes: &[u8]) -> usize {
    requires bytes.len() == 7u64;
    ensures result == 7u64;
} by {
    step_until(function.exit);
    close();
}
fn first_len(bytes: &[u8]) -> usize {
    requires bytes.len() == 7u64;
    ensures result == 2u64;
}
"#;
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let output = p.cli(&["verify", "--trace-proof", "front"]);
    let trace = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.status.success(), "{trace}");
    assert!(trace.contains("proof trace"), "{trace}");
    assert!(trace.contains("__rust_mir_17 = tail.len()"), "{trace}");
    assert!(!trace.contains("MIR local "), "{trace}");
    assert!(
        trace
            .split(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_')
            .all(|word| !word.starts_with("__rust_mir_") || word == "__rust_mir_17"),
        "{trace}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: refreshes a Charon capture"]
fn rust_refuses_unclassified_compiler_storage_and_accepts_written_names() {
    let p = Project::new(
        "fn read(word: &u32) -> u32 { *word }
         pub fn named(x: u32) -> u32 {
             let __rust_mir_4 = x % 4;
             read(&__rust_mir_4)
         }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(
        r#"verifying "borrow.rs";
fn read(word: &u32) -> u32 { views *word; ensures result == *word; }
fn named(x: u32) -> u32 { ensures result == x % 4u32; }
"#,
        &prepared,
    )
    .unwrap();

    let p = Project::new(
        "macro_rules! borrowed { ($x:expr) => { &($x % 4) } }
         fn read(word: &u32) -> u32 { *word }
         pub fn unclassified(x: u32) -> u32 { read(borrowed!(x)) }",
    );
    let error = p.refresh().unwrap_err();
    assert!(error.contains("unsupported Rust construct"), "{error}");
    assert!(
        error.contains("unnamed compiler local requires storage"),
        "{error}"
    );
    assert!(!error.contains("__rust_mir_"), "{error}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: refreshes a Charon capture"]
fn rust_borrowed_scalar_expressions_use_written_storage_occurrences() {
    let p = Project::new(
        "fn read(word: &u32) -> u32 { *word }
         pub fn borrowed_value(x: u32) -> u32 {
             let first = read(&(x % 4));
             let second = read(&(x / 4));
             first * 10 + second
         }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let function = prepared
        .export()
        .functions
        .iter()
        .find(|function| function.name == "borrowed_value")
        .unwrap();
    let mut ordinals: Vec<_> = function
        .mir
        .as_ref()
        .unwrap()
        .borrowed_scalars
        .values()
        .copied()
        .collect();
    ordinals.sort_unstable();
    assert_eq!(ordinals, [0, 1]);

    let sidecar = r#"verifying "borrow.rs";
fn read(word: &u32) -> u32 { views *word; ensures result == *word; }
fn borrowed_value(x: u32) -> u32 { requires x == 7u32; ensures result == 31u32; }
"#;
    let file = p.root.join("borrow.click");
    fs::write(&file, sidecar).unwrap();
    let output = p.cli(&["verify", "--trace-proof", "borrowed_value"]);
    let trace = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        trace
            .matches("steps through: declare <temporary storage>")
            .count(),
        2,
        "{trace}"
    );
    assert!(!trace.contains("__rust_mir_"), "{trace}");
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("31u32", "33u32"),
            &prepared,
        )
        .is_err()
    );
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures result == 31u32; }"),
            "--in-place",
        ],
    );
    let expanded = fs::read_to_string(&file).unwrap();
    assert!(
        !expanded.contains("__rust_mir_") && !expanded.contains(".temporary("),
        "{expanded}"
    );
    assert_cli(&p, &["verify"]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: refreshes a Charon capture"]
fn rust_borrowed_array_literals_use_written_occurrences_and_lifetimes() {
    let p = Project::new(
        "fn read(words: &[u32; 2]) -> u32 { words[0] }
         pub fn borrowed_array(x: u32) -> u32 {
             let first = read(&[x, 7]);
             read(&[first; 2])
         }",
    );
    p.refresh().unwrap();
    let sidecar = r#"verifying "borrow.rs";
fn read(words: &[u32; 2]) -> u32 {
    views words[0..2];
    ensures result == words[0];
}
fn borrowed_array(x: u32) -> u32 {
    ensures result == x;
} by {
    step_until(statement(0).call(read, 0).entry);
    have borrowed_array.compound_literal(0)[1] == 7u32 by close();
    step_until(statement(1).call(read, 0).entry);
    have borrowed_array.compound_literal(1)[1] == x by close();
    have at(statement(0).call(read, 0).entry, borrowed_array.compound_literal(0)[1]) == 7u32 by close();
    step_until(function.exit);
    close();
}
"#;
    let file = p.root.join("borrow.click");
    fs::write(&file, sidecar).unwrap();
    let output = p.cli(&["verify", "--trace-proof", "borrowed_array"]);
    let trace = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(trace.contains("compound_literal(0)"), "{trace}");
    assert!(trace.contains("compound_literal(1)"), "{trace}");
    assert!(!trace.contains("__rust_mir_"), "{trace}");

    let expired = sidecar.replace(
        "at(statement(0).call(read, 0).entry, borrowed_array.compound_literal(0)[1])",
        "borrowed_array.compound_literal(0)[1]",
    );
    fs::write(&file, expired).unwrap();
    let output = p.cli(&["verify"]);
    assert!(
        !output.status.success(),
        "an expired array literal must be unreadable"
    );

    fs::write(&file, sidecar).unwrap();
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures result == x;\n} ‸by {"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
    let expanded = fs::read_to_string(file).unwrap();
    assert!(!expanded.contains("__rust_mir_"), "{expanded}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: refreshes a Charon capture"]
fn rust_borrowed_struct_literal_fields_use_written_occurrences() {
    let p = Project::new(
        "pub struct Pair { pub value: u32, pub spare: u32 }
         fn read(pair: &Pair) -> u32 { pair.value }
         pub fn borrowed_record(x: u32) -> u32 {
             let named = [x, 7u32];
             read(&Pair { value: named[0], spare: 9 })
         }",
    );
    p.refresh().unwrap();
    let sidecar = r#"verifying "borrow.rs";
fn read(pair: &Pair) -> u32 {
    views pair.value;
    ensures result == pair.value;
}
fn borrowed_record(x: u32) -> u32 { ensures result == x; } by {
    step_until(statement(1).call(read, 0).entry);
    have borrowed_record.compound_literal(1).value == x by close();
    step_until(function.exit);
    have at(statement(1).call(read, 0).entry, borrowed_record.compound_literal(1).spare) == 9u32 by close();
    close();
}
"#;
    let file = p.root.join("borrow.click");
    fs::write(&file, sidecar).unwrap();
    let output = p.cli(&["verify", "--trace-proof", "borrowed_record"]);
    let trace = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        trace.contains("declare aggregate \"borrow.rs\"::borrowed_record.compound_literal(1)"),
        "{trace}"
    );
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("fn borrowed_record(x: u32) -> u32 { ensures result == x; } ‸by {"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: refreshes a Charon capture"]
fn rust_if_expression_carries_its_scalar_value_without_a_local() {
    let p = Project::new("pub fn joined_value(x: u32) -> u32 { (if x == 0 { 3 } else { x }) % 2 }");
    p.refresh().unwrap();
    let sidecar = r#"verifying "borrow.rs";
fn joined_value(x: u32) -> u32 {
    ensures result == (if x == 0u32 { 1u32 } else { x % 2u32 });
} by {
    if x == 0u32 {
        step_until(function.exit);
        have statement(0).result == 3u32 by close();
        close();
    } else {
        step_until(function.exit);
        have statement(0).result == x by close();
        close();
    }
}
"#;
    let file = p.root.join("borrow.click");
    fs::write(&file, sidecar).unwrap();
    let output = p.cli(&["verify", "--trace-proof", "joined_value"]);
    let trace = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(trace.contains("proof trace"), "{trace}");
    assert!(!trace.contains("__rust_mir_"), "{trace}");

    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures result == (if x == 0u32 { 1u32 } else { x % 2u32 });\n} ‸by {"),
            "--in-place",
        ],
    );
    let expanded = fs::read_to_string(file).unwrap();
    assert!(!expanded.contains("__rust_mir_"), "{expanded}");
    assert_cli(&p, &["verify"]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_split_at_endpoints_and_full_width_lengths_verify() {
    let p = Project::new(
        "pub fn length(bytes: &[u8], mid: usize) -> usize { let (left, right) = bytes.split_at(mid); right.len() }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    for (length, midpoint) in [
        (0u64, 0u64),
        (4, 0),
        (4, 4),
        (2147483647, 2147483647),
        (4294967296, 1),
        (u64::MAX, 0),
    ] {
        let sidecar = format!(
            "verifying \"borrow.rs\"; fn length(bytes: &[u8], mid: usize) -> usize {{ requires bytes.len() == {length}u64; requires mid == {midpoint}u64; ensures result == {}u64; }}",
            length - midpoint
        );
        ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn rust_split_at_checks_its_bound_at_full_width() {
    let p = Project::new(
        "pub fn length(bytes: &[u8], mid: usize) -> usize { let (left, right) = bytes.split_at(mid); right.len() }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = |length: u64, midpoint: u64| {
        format!(
            "verifying \"borrow.rs\"; fn length(bytes: &[u8], mid: usize) -> usize {{ requires bytes.len() == {length}u64; requires mid == {midpoint}u64; ensures result == result; }}"
        )
    };
    // A midpoint past the length panics, whatever its width: the library
    // contract's precondition is unmet.
    for (length, midpoint) in [(0u64, 1u64), (4, 5), (4, 4294967296)] {
        let error =
            ProgramVerificationSession::new_program_prepared(&sidecar(length, midpoint), &prepared)
                .err()
                .expect("invalid split must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        assert!(
            error.message().contains("precondition clause 1 of"),
            "{}",
            error.message()
        );
    }
    // A midpoint at a length past 32 bits splits: the offset is a 64-bit
    // element index, with no narrower bound on it (`design/typed-indices.md`).
    for (length, midpoint) in [(u64::MAX, u64::MAX), (4294967296, 4294967296)] {
        ProgramVerificationSession::new_program_prepared(&sidecar(length, midpoint), &prepared)
            .unwrap_or_else(|error| panic!("{length}, {midpoint}: {}", error.message()));
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 14 s, over the gate's per-test budget (2026-10-06)"]
fn rust_split_at_rejects_unsupported_results_and_mutation() {
    assert_native_boundary_proof(
        "pub fn bad(bytes: &[u8]) { let pair = bytes.split_at(1); }",
        "verifying \"borrow.rs\"; fn bad(bytes: &[u8]) { requires bytes.len() == 4u64; ensures 1 == 1; }",
    );

    assert_native_boundary_proof(
        "pub fn bad(bytes: &[u8; 4]) { let (left, right) = bytes.split_at(1); }",
        "verifying \"borrow.rs\"; fn bad(bytes: &[u8; 4]) {  ensures 1 == 1; }",
    );

    assert_native_boundary_proof(
        "pub fn bad(bytes: &mut [u8]) { let (left, right) = bytes.split_at(1); }",
        "verifying \"borrow.rs\"; fn bad(bytes: &mut [u8]) { requires bytes.len() == 4u64; ensures 1 == 1; }",
    );

    assert_native_boundary_proof(
        "pub fn bad(bytes: &[u8]) { let (left, _) = bytes.split_at(1); }",
        "verifying \"borrow.rs\"; fn bad(bytes: &[u8]) { requires bytes.len() == 4u64; ensures 1 == 1; }",
    );

    // A mutable byte split calls the library's `slice::split_at_mut<u8>`.
    assert_native_boundary_proof(
        "pub fn bad(bytes: &mut [u8]) { let (left, right) = bytes.split_at_mut(1); }",
        "verifying \"borrow.rs\"; fn bad(bytes: &mut [u8]) { requires bytes.len() == 4u64; ensures 1 == 1; }",
    );

    for (source, message) in [
        (
            "pub fn bad(bytes: &[u8]) { let (left, right) = bytes.split_at(1); right[0] = 7; }",
            "cannot assign",
        ),
        (
            "pub fn bad(values: &mut [bool]) { let (left, right) = values.split_at_mut(1); }",
            "does not support slice elements other than integers",
        ),
    ] {
        let p = Project::new(source);
        let error = p.refresh().unwrap_err();
        assert!(error.contains(message), "expected {message}: {error}");
        assert!(!p.artifact("borrow.rs").exists());
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 12 s, over the gate's per-test budget (2026-10-06)"]
fn rust_split_at_empty_results_reject_indexing() {
    for (length, midpoint, result_slice) in [
        (0u64, 0u64, "left"),
        (0, 0, "right"),
        (4, 0, "left"),
        (4, 4, "right"),
    ] {
        let p = Project::new(&format!(
            "pub fn read(bytes: &[u8], mid: usize) -> u8 {{ let (left, right) = bytes.split_at(mid); {result_slice}[0] }}"
        ));
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        let sidecar = format!(
            "verifying \"borrow.rs\"; fn read(bytes: &[u8], mid: usize) -> u8 {{ requires bytes.len() == {length}u64; requires mid == {midpoint}u64; views bytes[0..{length}]; ensures result == result; }}"
        );
        let error = ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
            .err()
            .expect("empty result read must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        assert!(
            error.message().contains("Rust slice index panic check"),
            "{}",
            error.message()
        );
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 6s in the parallel gate"]
fn rust_split_at_calls_nested_splits_aliases_and_argument_evaluation_verify() {
    let p = Project::new(
        r#"
pub fn first(bytes: &[u8]) -> u8 { bytes[0] }
pub fn nested(bytes: &[u8]) -> u8 {
    let (left, right) = bytes.split_at(1);
    let (prefix, suffix) = right.split_at(1);
    let alias = suffix;
    first(alias)
}
pub fn retarget(bytes: &[u8]) -> usize {
    let (mut left, right) = bytes.split_at(1);
    left = right;
    left.len()
}
pub fn shadow(bytes: &[u8]) -> usize {
    let (bytes, tail) = bytes.split_at(bytes.len() - 1);
    bytes.len()
}
pub fn next(counter: &mut u32) -> usize {
    let old = *counter;
    *counter += 1;
    old as usize
}
pub fn once(bytes: &[u8], counter: &mut u32) -> usize {
    let (left, right) = bytes.split_at(next(counter));
    right.len()
}
"#,
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = r#"verifying "borrow.rs";
fn first(bytes: &[u8]) -> u8 {
    requires bytes.len() == 2u64;
    views bytes[0..1];
    ensures result == bytes[0];
}
fn nested(bytes: &[u8]) -> u8 {
    requires bytes.len() == 4u64;
    views bytes[0..4];
    ensures result == bytes[2];
    ensures bytes[0] == old(bytes[0]);
    ensures bytes[3] == old(bytes[3]);
}
fn retarget(bytes: &[u8]) -> usize {
    requires bytes.len() == 4u64;
    ensures result == 3u64;
}
fn shadow(bytes: &[u8]) -> usize {
    requires bytes.len() == 4u64;
    ensures result == 3u64;
}
fn next(counter: &mut u32) -> usize {
    requires *counter == 1u32;
    owns *counter;
    ensures result == 1u64;
    ensures *counter == 2u32;
}
fn once(bytes: &[u8], counter: &mut u32) -> usize {
    requires bytes.len() == 4u64;
    requires *counter == 1u32;
    owns *counter;
    ensures result == 3u64;
    ensures *counter == 2u32;
}
"#;
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("ensures *counter == 2u32;", "ensures *counter == 3u32;"),
            &prepared
        )
        .is_err()
    );
    assert_cli(&p, &["expand", "--claim", &p.claim("fn once(bytes: &[u8], counter: &mut u32) -> usize {\n    requires bytes.len() == 4u64;\n    requires *counter == 1u32;\n    owns *counter;\n    ‸ensures result == 3u64;"), "--in-place"]);
    assert_cli(&p, &["verify"]);
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 6s in the parallel gate"]
fn rust_byte_slices_indexing_calls_and_expansion_verify() {
    let p = Project::new(SLICES_SOURCE);
    let sidecar = SLICES_SIDECAR.replace("bytes.rs", "borrow.rs");
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    assert_cli(&p, &["audit", "expansion"]);
    for claim in [
        "ensures result == bytes[index];",
        "ensures bytes[index] == value;",
        "ensures result == bytes.len();",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
        assert_cli(&p, &["verify"]);
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_byte_slices_variable_length_indexing_verify() {
    let p = Project::new("pub fn read(bytes:&[u8], index:usize)->u8 { bytes[index] }");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\";
fn read(bytes: &[u8], index: usize) -> u8 {
    requires index < bytes.len();
    views *bytes;
    ensures result == bytes[index];
}";
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    assert_cli(&p, &["audit", "expansion"]);
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures result == bytes[index];"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 11 s, over the gate's per-test budget (2026-10-06)"]
fn rust_byte_slices_reject_panics_and_missing_write_authority() {
    for (source, signature, resource, index) in [
        (
            "pub fn bad(bytes:&[u8], index:usize)->u8 { bytes[index] }",
            "fn bad(bytes: &[u8], index: usize) -> u8",
            "views",
            0u64,
        ),
        (
            "pub fn bad(bytes:&[u8], index:usize)->u8 { bytes[index] }",
            "fn bad(bytes: &[u8], index: usize) -> u8",
            "views",
            4,
        ),
        (
            "pub fn bad(bytes:&[u8], index:usize)->u8 { bytes[index] }",
            "fn bad(bytes: &[u8], index: usize) -> u8",
            "views",
            4294967296,
        ),
        (
            "pub fn bad(bytes:&mut [u8], index:usize) { bytes[index] = 7; }",
            "fn bad(bytes: &mut [u8], index: usize)",
            "views",
            1,
        ),
    ] {
        let p = Project::new(source);
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        let length = if index == 0 { 0 } else { 4 };
        let sidecar = format!(
            "verifying \"borrow.rs\"; {signature} {{ requires bytes.len() == {length}u64; requires index == {index}u64; {resource} bytes[0..{length}]; }}"
        );
        let error = ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
            .err()
            .expect("unsafe slice contract must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        if resource == "views" && signature.contains("&mut") {
            assert!(error.message().contains("owns"), "{}", error.message());
        } else {
            assert!(
                error.message().contains("Rust slice index panic check"),
                "{}",
                error.message()
            );
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn rust_byte_slices_length_preserves_target_width_and_index_borrows_verify() {
    let p = Project::new(
        "pub fn length(bytes:&[u8])->usize { bytes.len() } pub fn replace(bytes:&mut [u8], index:usize) { let child = &mut bytes[index]; *child = 9; } pub fn shift(x:u32, n:usize)->u32 { x << n }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\";
fn length(bytes: &[u8]) -> usize { requires bytes.len() == 4294967296u64; ensures result == 4294967296u64; }
fn replace(bytes: &mut [u8], index: usize) { requires bytes.len() == 4u64; requires index < 4u64; owns bytes[0..4]; ensures bytes[index] == 9; }
fn shift(x: u32, n: usize) -> u32 { requires x == 1u32; requires n == 31u64; ensures result == 2147483648u32; } by { step_until(function.exit); rewrite(n, 31u64); rewrite(x, 1u32); close(); }";
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    let error = ProgramVerificationSession::new_program_prepared(
        &sidecar.replace("n == 31u64", "n == 4294967296u64"),
        &prepared,
    )
    .err()
    .expect("oversized usize shift must fail before truncation");
    assert!(
        error.message().contains("Rust shl panic check"),
        "{}",
        error.message()
    );
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("ensures result == 4294967296u64", "ensures result == 0u64"),
            &prepared
        )
        .is_err()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live compiler/extraction checks measured at 10–20 s"]
fn rust_byte_slice_unsupported_shapes_and_borrow_errors_are_refused() {
    assert_native_boundary_proof(
        "pub fn bad(bytes:&[u32])->usize { bytes.len() }",
        "verifying \"borrow.rs\"; fn bad(bytes: &[u32]) -> usize { ensures result == bytes.len(); }",
    );

    assert_native_boundary_proof(
        "pub fn bad(bytes:&mut [u8], index:usize) { bytes[index] += 1; }",
        "verifying \"borrow.rs\"; fn bad(bytes: &mut [u8], index: usize) { requires index < bytes.len(); requires bytes[index] < 255; owns *bytes; ensures bytes[index] == old(bytes[index]) + 1; } by { \
             step_until(function.exit); \
             have bytes[index] == ((old(bytes[index]) + 1u8) as u8) by { close(); } \
             have to_integer((old(bytes[index]) as i32) + 1) == to_integer(old(bytes[index])) + 1 by { close(); } \
             have to_integer((old(bytes[index]) as i32) + 1) <= 255 by { close(); } \
             have to_integer((old(bytes[index]) as i32) + 1) >= 0 by { close(); } }",
    );

    // A returned slice is one wide value since 5195ba5a; it imports.
    Project::new("pub fn bad(bytes:&[u8])->&[u8] { bytes }")
        .refresh()
        .unwrap();

    {
        let (source, message) = (
            "pub fn bad(bytes:&mut [u8]) { let child = &mut *bytes; bytes[0] = 1; child[0] = 2; }",
            "cannot",
        );
        let p = Project::new(source);
        let result = p.refresh();
        assert!(result.unwrap_err().contains(message), "{source}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.2s in the parallel gate"]
fn rust_fixed_array_references_indexing_and_reborrows_verify() {
    let p = gate_fixtures::project("arrays", include_str!("../examples/rust-arrays/arrays.rs"));
    let sidecar =
        include_str!("../examples/rust-arrays/arrays.click").replace("arrays.rs", "borrow.rs");
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();

    for function in ["length", "empty"] {
        let output = p.cli(&["verify", "--trace-proof", function]);
        let trace = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(trace.contains("proof trace"), "{trace}");
        assert!(!trace.contains("__rust_mir_"), "{trace}");
    }

    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("ensures words[1] == 7u32", "ensures words[1] == 8u32"),
            &prepared
        )
        .is_err()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 11 s, over the gate's per-test budget (2026-10-06)"]
fn rust_fixed_array_indices_reject_panics_before_narrowing() {
    for (length, index) in [(4, 4u64), (4, 4294967296), (0, 0), (4, u64::MAX)] {
        let p = Project::new(&format!(
            "pub fn read(bytes: &[u8; {length}], index: usize) -> u8 {{ bytes[index] }}"
        ));
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        let sidecar = format!(
            "verifying \"borrow.rs\"; fn read(bytes: &[u8; {length}], index: usize) -> u8 {{ requires index == {index}u64; views bytes[0..{length}]; }}"
        );
        let error = ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
            .err()
            .expect("array index must fail");
        assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
        assert!(
            error.message().contains("Rust array index panic check"),
            "{}",
            error.message()
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn rust_fixed_array_access_requires_memory_authority() {
    for (source, signature, resources) in [
        (
            "pub fn read(bytes: &[u8; 4]) -> u8 { bytes[0] }",
            "fn read(bytes: &[u8; 4]) -> u8",
            "views bytes[1..4];",
        ),
        (
            "pub fn write(words: &mut [u32; 3]) { words[1] = 7; }",
            "fn write(words: &mut [u32; 3])",
            "views words[0..3];",
        ),
    ] {
        let fixture = if source.contains("pub fn read") {
            "array-read"
        } else {
            "array-write"
        };
        let p = gate_fixtures::project(fixture, source);
        let prepared = p.prepared().unwrap();
        // With no clause, the reference's type grants the access.
        let derived = format!("verifying \"borrow.rs\"; {signature} {{ ensures 1 == 1; }}");
        ProgramVerificationSession::new_program_prepared(&derived, &prepared).unwrap();
        // A written clause states the authority instead, and must cover the
        // access.
        let sidecar =
            format!("verifying \"borrow.rs\"; {signature} {{ {resources} ensures 1 == 1; }}");
        let error = ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
            .err()
            .expect("array access requires authority");
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{}",
            error.message()
        );
        assert!(
            error
                .message()
                .contains(if resources.starts_with("views bytes") {
                    "views"
                } else {
                    "owns"
                }),
            "{}",
            error.message()
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 12 s, over the gate's per-test budget (2026-10-06)"]
fn rust_fixed_array_unsupported_shapes_and_conflicting_borrows_are_refused() {
    // An array reference returned as a slice unsizes into one slice value.
    Project::new("pub fn bad(bytes: &[u8; 4]) -> &[u8] { bytes }")
        .refresh()
        .unwrap();
    assert_native_boundary_proof(
        "pub fn bad(bytes: &mut [u8; 4]) { bytes[0] += 1; }",
        "verifying \"borrow.rs\"; fn bad(bytes: &mut [u8; 4]) { requires bytes[0] < 255; owns bytes[0..1]; ensures bytes[0] == old(bytes[0]) + 1; } by { \
             step_until(function.exit); \
             have bytes[0] == ((old(bytes[0]) + 1u8) as u8) by { close(); } \
             have to_integer((old(bytes[0]) as i32) + 1) == to_integer(old(bytes[0])) + 1 by { close(); } \
             have to_integer((old(bytes[0]) as i32) + 1) <= 255 by { close(); } \
             have to_integer((old(bytes[0]) as i32) + 1) >= 0 by { close(); } }",
    );

    for (source, message) in [
        (
            "pub fn bad(bytes: &[u64; 4]) -> u64 { bytes[0] }",
            "fixed arrays require i32, u8 or u32 elements",
        ),
        (
            "pub fn bad(words: &[u32; 536870912]) -> usize { words.len() }",
            "array unsize pointer/length/type mismatch",
        ),
        (
            "pub fn bad(bytes: [u8; 4]) -> u8 { bytes[0] }",
            "by-value Rust arrays",
        ),
        (
            "pub fn bad(bytes: &mut [u8; 4]) { let child = &mut bytes[0]; bytes[0] = 1; *child = 2; }",
            "cannot assign",
        ),
    ] {
        let p = Project::new(source);
        let error = p.refresh().unwrap_err();
        assert!(error.contains(message), "expected {message}: {error}");
        assert!(!p.artifact("borrow.rs").exists());
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 19 s, over the gate's per-test budget (2026-10-06)"]
fn rust_local_array_construction_and_whole_value_copies_verify() {
    let p = Project::new(include_str!("../examples/rust-array-values/arrays.rs"));
    let sidecar = include_str!("../examples/rust-array-values/arrays.click")
        .replace("arrays.rs", "borrow.rs");
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    for function in [
        "argument_order",
        "assignment_order",
        "zero_repeat_call",
        "ordered_calls",
    ] {
        let output = p.cli(&["verify", "--trace-proof", function]);
        let trace = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(trace.contains("proof trace"), "{trace}");
        assert!(!trace.contains("__rust_mir_"), "{trace}");
    }
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    for claim in [
        "ensures result == 5u32; }",
        "ensures result == 8; }",
        "ensures result == 8u32; }",
        "ensures target[0] == old(source[0]);",
        "fn repeat_call(value: &mut u32) -> u32 {\n    requires *value == 4u32;\n    owns value[0..1];\n    ensures result == 4u32;\n    ensures *value == 5u32;\n} ‸by {",
        "fn zero_repeat_call(value: &mut u32) -> usize {\n    requires *value == 4u32;\n    owns value[0..1];\n    ‸ensures result == 0u64;",
        "fn ordered_calls(value: &mut u32) -> u32 {\n    requires *value == 4u32;\n    owns value[0..1];\n    ‸ensures result == 5u32;",
        "fn argument_order(value: &mut u32) -> u32 {\n    requires *value == 4u32;\n    owns value[0..1];\n    ensures result == 4u32;\n    ensures *value == 5u32;\n} ‸by {",
        "fn assignment_order(value: &mut u32) -> u32 {\n    requires *value == 4u32;\n    owns value[0..1];\n    ‸ensures result == 4u32;",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
        assert_cli(&p, &["verify"]);
    }
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("ensures result == 8;", "ensures result == 16;"),
            &prepared
        )
        .is_err()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live compiler extraction"]
fn rust_array_initializer_keeps_the_first_call_result_across_the_second() {
    assert_native_boundary_proof(
        "fn next(value: &mut u32) -> u32 { let before = *value; *value = before + 1; before }
        pub fn first(value: &mut u32) -> u32 { let words = [next(value), next(value)]; words[0] }",
        "verifying \"borrow.rs\";
        fn next(value: &mut u32) -> u32 {
            requires *value < 255u32; owns value[0..1];
            ensures result == old(*value); ensures *value == old(*value) + 1u32;
        }
        fn first(value: &mut u32) -> u32 {
            requires *value == 4u32; owns value[0..1];
            ensures result == 4u32; ensures *value == 6u32;
        }",
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_whole_array_copies_require_authority_for_every_element() {
    let p = Project::new(include_str!("../examples/rust-array-values/arrays.rs"));
    let sidecar = include_str!("../examples/rust-array-values/arrays.click")
        .replace("arrays.rs", "borrow.rs");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    for unsupported in [
        sidecar.replace("views source[0..2];", "views source[0..1];"),
        sidecar.replace("owns target[0..2];", "views target[0..2];"),
        sidecar.replace("owns target[0..2];", "owns target[0..1];"),
    ] {
        assert!(
            ProgramVerificationSession::new_program_prepared(&unsupported, &prepared).is_err(),
            "unexpectedly verified: {unsupported}"
        );
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 15 s, over the gate's per-test budget (2026-10-06)"]
fn rust_arrays_coerce_to_byte_slices_with_lengths_and_authority() {
    let p = Project::new(include_str!("../examples/rust-array-slices/arrays.rs"));
    let sidecar = include_str!("../examples/rust-array-slices/arrays.click")
        .replace("arrays.rs", "borrow.rs");
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    for function in ["array_len", "mutate", "local", "borrow_shared"] {
        let output = p.cli(&["verify", "--trace-proof", function]);
        let trace = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(trace.contains("proof trace"), "{trace}");
        assert!(!trace.contains("__rust_mir_"), "{trace}");
    }
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    for claim in [
        "ensures result == 10; }",
        "fn alias(bytes: &mut [u8; 3]) -> u8 {\n    owns bytes[1..2];\n    ‸ensures result == 7;",
        "ensures result == 14; }",
        "fn empty() -> usize { ‸ensures result == 0u64; }",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
        assert_cli(&p, &["verify"]);
    }
    for incorrect in [
        sidecar.replace("ensures result == 4u64;", "ensures result == 1u64;"),
        sidecar.replace(
            "fn read(bytes: &[u8; 3]) -> u8 {\n    views bytes[0..1];\n    ensures result == bytes[0];",
            "fn read(bytes: &[u8; 3]) -> u8 {\n    views bytes[0..1];\n    ensures result == 0;",
        ),
        sidecar.replace(
            "fn mutate(bytes: &mut [u8; 3]) -> u8 {\n    owns bytes[1..2];",
            "fn mutate(bytes: &mut [u8; 3]) -> u8 {\n    views bytes[1..2];",
        ),
    ] {
        assert_ne!(incorrect, sidecar);
        assert!(ProgramVerificationSession::new_program_prepared(&incorrect, &prepared).is_err());
    }
    let overflow = Project::new(
        &include_str!("../examples/rust-array-slices/arrays.rs")
            .replace("[3u8, 5, 9]", "[255u8, 5, 9]"),
    );
    overflow.refresh().unwrap();
    let overflow_prepared = overflow.prepared().unwrap();
    let error = ProgramVerificationSession::new_program_prepared(&sidecar, &overflow_prepared)
        .err()
        .expect("overflow must be rejected");
    assert!(
        error.message().contains("Rust add panic check"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live compiler/extraction checks measured at 10–20 s"]
fn rust_array_to_slice_coercions_preserve_bounds_and_borrow_checks() {
    assert_native_boundary_proof(
        "pub fn bad(words: &[u32; 4]) -> usize { let s: &[u32] = words; s.len() }",
        "verifying \"borrow.rs\"; fn bad(words: &[u32; 4]) -> usize { ensures result == 4u64; }",
    );

    for (source, diagnostic) in [
        (
            "pub fn bad(bytes: &[u8; 4]) { let s: &mut [u8] = bytes; s[0] = 1; }",
            "mismatched types",
        ),
        (
            "pub fn bad(bytes: &mut [u8; 4]) { let s: &mut [u8] = bytes; bytes[0] = 1; s[0] = 2; }",
            "cannot assign",
        ),
    ] {
        let p = Project::new(source);
        let error = p.refresh().unwrap_err();
        assert!(error.contains(diagnostic), "expected {diagnostic}: {error}");
    }
    let p = Project::new(
        "pub fn read(bytes: &[u8; 2], index: usize) -> u8 { let s: &[u8] = bytes; s[index] }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    for index in ["2u64", "4294967296u64", "18446744073709551615u64"] {
        let sidecar = format!(
            "verifying \"borrow.rs\"; fn read(bytes: &[u8; 2], index: usize) -> u8 {{ requires index == {index}; views bytes[0..2]; ensures result == 0; }}"
        );
        assert!(ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).is_err());
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn rust_local_array_authority_and_copies_scale_with_array_length() {
    let mut samples = Vec::new();
    for length in [4, 16, 64] {
        let source = format!(
            "pub fn first(bytes: &[u8]) -> u8 {{ bytes[0] }} pub fn run() -> u8 {{ let bytes = [7u8; {length}]; let copied = bytes; first(&copied) }}"
        );
        let p = gate_fixtures::project(&format!("array-scale-{length}"), &source);
        let prepared = p.prepared().unwrap();
        let sidecar = "verifying \"borrow.rs\"; fn first(bytes: &[u8]) -> u8 { requires bytes.len() > 0u64; requires bytes.len() <= 2147483647u64; views bytes[0..1]; ensures result == bytes[0]; } fn run() -> u8 { ensures result == 7; }";
        let (result, work) = click::instrumentation::measure_deterministic_work(|| {
            ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        });
        result.unwrap();
        assert!(work > 0);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1] <= pair[0] * 8,
            "array verification grew faster than its explicit operations: {samples:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_array_to_slice_calls_preserve_untouched_local_elements() {
    let p = Project::new(
        "pub fn first(bytes: &[u8]) -> u8 { bytes[0] } pub fn set(bytes: &mut [u8]) { bytes[1] = 7; } pub fn untouched() -> u8 { let mut bytes = [3u8, 5, 9]; set(&mut bytes); bytes[0] } pub fn initial() -> u8 { let bytes = [3u8, 5, 9]; first(&bytes) }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\"; fn first(bytes: &[u8]) -> u8 { requires bytes.len() > 0u64; requires bytes.len() <= 2147483647u64; views bytes[0..1]; ensures result == bytes[0]; } fn set(bytes: &mut [u8]) { requires bytes.len() > 1u64; requires bytes.len() <= 2147483647u64; owns bytes[1..2]; ensures bytes[1] == 7; } fn untouched() -> u8 { ensures result == 3; } fn initial() -> u8 { ensures result == 3; }";
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
}

const USIZE_SOURCE: &str = include_str!("../examples/rust-usize/arithmetic.rs");
const USIZE_SIDECAR: &str = include_str!("../examples/rust-usize/arithmetic.click");

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn rust_usize_arithmetic_casts_and_expansion_verify() {
    let p = gate_fixtures::project("usize", USIZE_SOURCE);
    let sidecar = USIZE_SIDECAR.replace("arithmetic.rs", "borrow.rs");
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    let general_mul = sidecar.replace(
        r#"fn mul(x: usize, y: usize) -> usize {
    requires x == 4294967296u64;
    requires y == 2147483648u64;
    ensures result == 9223372036854775808u64;
}"#,
        r#"fn mul(x: usize, y: usize) -> usize {
    requires y != 0u64;
    requires x <= 18446744073709551615u64 / y;
    ensures result == x * y;
} by {
    apply(usize::product_bound_from_division(x, y));
    apply(usize::multiply_to_integer(x, y));
    step_until(function.exit); close();
}"#,
    );
    assert_ne!(general_mul, sidecar);
    let general_mul = format!("import click::rust::usize;\n{general_mul}");
    ProgramVerificationSession::new_program_prepared(&general_mul, &prepared).unwrap();
    let expanded = click::surface::expand_program_prepared_claim_source_by_label(
        &general_mul,
        &prepared,
        &claims::claim_prepared(&general_mul, &prepared, "ensures result == x * y;\n} ‸by {"),
    )
    .unwrap();
    ProgramVerificationSession::new_program_prepared(&expanded, &prepared).unwrap();
    let overflow_guard = general_mul.replace(
        "requires x <= 18446744073709551615u64 / y;",
        "requires x <= 18446744073709551615u64 / y + 1u64;",
    );
    assert_ne!(overflow_guard, general_mul);
    assert!(ProgramVerificationSession::new_program_prepared(&overflow_guard, &prepared).is_err());
    for changed in [
        sidecar.replace("requires index == 0u64;", "requires index == 1u64;"),
        sidecar.replace(
            "requires index == 0u64;",
            "requires index == 18446744073709551615u64;",
        ),
        sidecar.replace(
            "ensures result == bytes.len() + 1u64;",
            "ensures result == bytes.len();",
        ),
    ] {
        // A valid Rust slice is bounded by isize::MAX. Requiring a length
        // of u64::MAX would make the contract vacuous, not test overflow.
        assert_ne!(changed, sidecar);
        assert!(ProgramVerificationSession::new_program_prepared(&changed, &prepared).is_err());
    }
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace(
                "ensures result == 9223372036854775808u64;",
                "ensures result == 0u64;"
            ),
            &prepared,
        )
        .is_err()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 18 s, over the gate's per-test budget (2026-10-06)"]
fn rust_usize_panic_paths_are_rejected() {
    for (expression, precondition) in [
        ("x + 1", "x == 18446744073709551615u64"),
        ("x - 1", "x == 0u64"),
        ("x * 2", "x == 9223372036854775808u64"),
        ("1 / x", "x == 0u64"),
        ("1 % x", "x == 0u64"),
        ("1 << x", "x == 64u64"),
        ("1 >> x", "x == 4294967296u64"),
        ("1 << x", "x == 18446744073709551615u64"),
    ] {
        let p = Project::new(&format!("pub fn bad(x:usize)->usize {{ {expression} }}"));
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        let sidecar = format!(
            "verifying \"borrow.rs\"; fn bad(x: usize) -> usize {{ requires {precondition}; ensures result == result; }}"
        );
        assert!(
            ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).is_err(),
            "accepted {expression} at {precondition}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 26 s, over the gate's per-test budget (2026-10-06)"]
fn rust_usize_boundaries_and_nested_checks() {
    for (source, return_type, precondition, expected, valid) in [
        (
            "x + 0",
            "usize",
            "x == 18446744073709551615u64",
            "18446744073709551615u64",
            true,
        ),
        (
            "x * 0",
            "usize",
            "x == 18446744073709551615u64",
            "0u64",
            true,
        ),
        (
            "x * 1",
            "usize",
            "x == 18446744073709551615u64",
            "18446744073709551615u64",
            true,
        ),
        (
            "x - 1",
            "usize",
            "x == 9223372036854775808u64",
            "9223372036854775807u64",
            true,
        ),
        (
            "x / 2",
            "usize",
            "x == 18446744073709551615u64",
            "9223372036854775807u64",
            true,
        ),
        (
            "x % 2",
            "usize",
            "x == 18446744073709551615u64",
            "1u64",
            true,
        ),
        (
            "{ let mut y = x; y += 1; y -= 1; y *= 1; y /= 1; y %= 2; y <<= 63; y >>= 63; y }",
            "usize",
            "x == 4294967297u64",
            "1u64",
            true,
        ),
        (
            "(x + 1) as u32",
            "u32",
            "x == 18446744073709551615u64",
            "0u32",
            false,
        ),
        (
            "false && x + 1 > 0",
            "bool",
            "x == 18446744073709551615u64",
            "false",
            true,
        ),
        (
            "true || x + 1 > 0",
            "bool",
            "x == 18446744073709551615u64",
            "true",
            true,
        ),
        (
            "true && x + 1 > 0",
            "bool",
            "x == 18446744073709551615u64",
            "true",
            false,
        ),
    ] {
        let p = Project::new(&format!(
            "pub fn check(x:usize)->{return_type} {{ {source} }}"
        ));
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        let sidecar = format!(
            "verifying \"borrow.rs\"; fn check(x: usize) -> {return_type} {{ requires {precondition}; ensures result == {expected}; }}"
        );
        let result = ProgramVerificationSession::new_program_prepared(&sidecar, &prepared);
        assert_eq!(result.is_ok(), valid, "{source}: {:?}", result.err());
    }
    let p = Project::new("pub fn right(x:usize, n:i32)->usize { x >> n }");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\"; fn right(x: usize, n: i32) -> usize { requires n == -1; ensures result == result; }";
    assert!(ProgramVerificationSession::new_program_prepared(sidecar, &prepared).is_err());
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn rust_while_loop_invariants_verify_and_expand() {
    let p = gate_fixtures::project("loops", include_str!("../examples/rust-loops/loops.rs"));
    let prepared = p.prepared().unwrap();
    let sidecar =
        include_str!("../examples/rust-loops/loops.click").replace("loops.rs", "borrow.rs");
    let (_, verified) =
        ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    assert_eq!(verified.len(), 3);
    for false_claim in [
        sidecar.replace("ensures result == n;", "ensures result == n + 1;"),
        sidecar.replace("invariant i <= bytes.len();", "invariant i < bytes.len();"),
        sidecar.replace("decreases bytes.len() - i;", "decreases i;"),
        sidecar.replace("requires value == 1;", "requires value == 2147483647;"),
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(&false_claim, &prepared).is_err());
    }
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 18 s, over the gate's per-test budget (2026-10-06)"]
fn rust_while_loop_rejects_unsupported_control_flow_and_guards() {
    {
        let p = Project::new("pub fn bad() { while true { continue; } }");
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        assert!(
            ProgramVerificationSession::new_program_prepared(
                "verifying \"borrow.rs\"; fn bad() { ensures 1 == 1; }",
                &prepared
            )
            .is_err()
        );
    }

    {
        let p = Project::new("pub fn bad() { 'outer: while true {} }");
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        assert!(
            ProgramVerificationSession::new_program_prepared(
                "verifying \"borrow.rs\"; fn bad() { ensures 1 == 1; }",
                &prepared
            )
            .is_err()
        );
    }

    assert_native_boundary_proof(
        "pub fn bad() { while true { break; } }",
        "verifying \"borrow.rs\"; fn bad() { ensures 1 == 1; }",
    );

    for (source, diagnostic) in [
        (
            "pub fn bad(mut i:i32, n:i32) { while i + 1 < n { i += 1; } }",
            "MIR while header requires pure scalar copies and comparisons",
        ),
        (
            "fn guard()->bool { false } pub fn bad() { while guard() {} }",
            "MIR loop requires a conditional while header",
        ),
        (
            "pub fn bad(bytes:&[u8]) { while bytes[0] != 0 {} }",
            "MIR while header requires pure scalar copies and comparisons",
        ),
    ] {
        let p = Project::new(source);
        let error = p.refresh().unwrap_err();
        assert!(error.contains(diagnostic), "expected {diagnostic}: {error}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live compiler/extraction checks measured at 10–20 s"]
fn rust_while_loop_panic_paths_are_rejected() {
    for (source, signature, invariant) in [
        (
            "pub fn bad(mut i:i32) { while i >= 0 { i += 1; } }",
            "fn bad(i: i32)",
            "i >= 0",
        ),
        (
            "pub fn bad(mut i:usize) { while i <= 18446744073709551615usize { i += 1; } }",
            "fn bad(i: usize)",
            "i <= 18446744073709551615u64",
        ),
        (
            "pub fn bad(bytes:&[u8]) { let mut i=0usize; while i <= bytes.len() { let _byte=bytes[i]; i += 1; } }",
            "fn bad(bytes: &[u8])",
            "i <= bytes.len()",
        ),
    ] {
        let p = Project::new(source);
        if let Err(error) = p.refresh() {
            assert!(error.contains("MIR while header"), "{error}");
            continue;
        }
        let prepared = p.prepared().unwrap();
        let prefix = "step_until(loop(0).entry);";
        let requirements = if signature.contains("bytes") {
            "requires bytes.len() <= 2147483647u64; views *bytes;"
        } else {
            ""
        };
        let sidecar = format!(
            "verifying \"borrow.rs\"; {signature} {{ {requirements} }} by {{ {prefix} loop {{ invariant {invariant}; }} step_until(function.exit); close(); }}"
        );
        let error = ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
            .err()
            .expect("panic path must be rejected");
        assert!(
            !error.message().contains("requires the execution frontier"),
            "{}",
            error.message()
        );
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_nested_while_loop_invariants_keep_preorder_indices() {
    let p = Project::new(
        "pub fn nested()->i32 { let mut i=0; while i < 1 { let mut j=0; while j < 1 { j += 1; } i += 1; } i }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\"; fn nested() -> i32 { ensures result == 1; } by { step_until(loop(0).entry); loop { decreases 1-i; invariant 0<=i and i<=1; maintain by { step_until(loop(1).entry); loop { decreases 1-j; invariant 0<=j and j<=1; } step_until(loop.back_edge); } } step_until(function.exit); close(); }";
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures result == 1; } ‸by {"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn rust_readable_local_names_preserve_shadowed_binding_identities() {
    let p = Project::new(
        "pub fn run(n:i32)->i32 { let n=2; let n=n+1; let __rust_checked_0=n+1; __rust_checked_0 }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\"; fn run(n: i32) -> i32 { ensures result == 4; }";
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("result == 4", "result == 3"),
            &prepared
        )
        .is_err()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: refreshes a Charon capture"]
fn rust_shadowed_slice_lengths_use_the_binding_at_the_selected_point() {
    let p = Project::new(
        r#"
pub fn shadow(bytes: &[u8]) -> usize {
    let (slice, tail) = bytes.split_at(1);
    let first = slice.len();
    let (slice, _) = tail.split_at(2);
    let second = slice.len();
    first + second
}
"#,
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = r#"verifying "borrow.rs";
fn shadow(bytes: &[u8]) -> usize {
    requires bytes.len() == 4u64;
    ensures result == 3u64;
} by {
    step_until(assignment(first, 0).entry);
    have slice.len() == 1u64;
    let first_slice = statement(0).exit;
    step_until(assignment(second, 0).entry);
    have slice.len() == 2u64;
    have at(first_slice, slice.len()) == 1u64;
    step_until(function.exit);
    close();
}
"#;
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: refreshes a Charon capture"]
fn rust_slice_length_follows_the_receiver_scope_in_proofs() {
    let p = Project::new(
        r#"
pub fn shadow(bytes: &[u8]) -> usize {
    let (bytes, tail) = bytes.split_at(1);
    let first = bytes.len();
    let (bytes, _) = tail.split_at(2);
    let second = bytes.len();
    first + second
}
"#,
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = r#"verifying "borrow.rs";
fn shadow(bytes: &[u8]) -> usize {
    requires bytes.len() == 4u64;
    ensures result == 3u64;
} by {
    step_until(assignment(first, 0).entry);
    have bytes.len() == 1u64;
    have program::bytes.len() == 1u64;
    let first_slice = statement(0).exit;
    step_until(assignment(second, 0).entry);
    have bytes.len() == 2u64;
    have program::bytes.len() == 2u64;
    have old(program::bytes.len()) == 4u64;
    have at(first_slice, bytes.len()) == 1u64;
    have at(function.entry, program::bytes.len()) == 4u64;
    step_until(function.exit);
    have bytes.len() == 4u64;
    have program::bytes.len() == 4u64;
    close();
}
"#;
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 14 s, over the gate's per-test budget (2026-10-06)"]
fn rust_byte_sum_proves_exact_prefix_sum_and_expands() {
    let p = Project::new(include_str!("../examples/rust-byte-sum/sum.rs"));
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar =
        include_str!("../examples/rust-byte-sum/sum.click").replace("sum.rs", "borrow.rs");
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    for invalid in [
        sidecar.replace(
            "ensures result == old(prefix",
            "ensures result + 1 == old(prefix",
        ),
        sidecar.replace("invariant i <= bytes.len();", "invariant i < bytes.len();"),
        sidecar.replace(
            "invariant total == prefix(bytes, i);",
            "invariant total + 1 == prefix(bytes, i);",
        ),
        sidecar.replace("decreases bytes.len() - i;", "decreases i;"),
        sidecar.replace("requires bytes.len() <= 1000u64;", ""),
    ] {
        assert_ne!(invalid, sidecar, "negative proof must change the sidecar");
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    assert_rust_loop_condition_has_no_generated_local(&p, "sum");
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures result == old(prefix(bytes, bytes.len()));\n} ‸by {"),
            "--in-place",
        ],
    );
    let expanded = fs::read_to_string(p.root.join("borrow.click")).unwrap();
    assert!(!expanded.contains("contradiction("), "{expanded}");
    assert_cli(&p, &["verify"]);
}

#[cfg(not(feature = "fast-gate"))]
fn assert_rust_loop_condition_has_no_generated_local(p: &Project, function: &str) {
    let output = p.cli(&["verify", "--trace-proof", function]);
    let trace = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(trace.contains("proof trace"), "{trace}");
    assert!(!trace.contains("__rust_mir_"), "{trace}");
}

#[cfg(not(feature = "fast-gate"))]
fn assert_slice_iterator_artifact(p: &Project) {
    let prepared = p.prepared().unwrap();
    let function = prepared
        .export()
        .functions
        .iter()
        .find(|f| f.name == "sum")
        .unwrap();
    let mir = function.mir.as_ref().unwrap();
    assert!(function.body.is_empty());
    assert!(
        mir.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(
                s,
                click::languages::rust::schema::MirStatement::SharedArrayInitialize { .. }
            ))
    );
    assert!(
        mir.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(
                s,
                click::languages::rust::schema::MirStatement::SharedArrayNext { .. }
            ))
    );
    let text = serde_json::to_string(mir).unwrap();
    assert!(!text.contains("__rust_iter_index"));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2s in the parallel gate; other gate tests reach the same code"]
fn rust_empty_slice_iterator_needs_no_read_authority() {
    for expression in ["bytes", "bytes.iter()"] {
        let source = format!(
            "pub fn empty(bytes: &[u8]) -> i32 {{ for byte in {expression} {{ let _value = *byte; }} 0 }}"
        );
        let fixture = if expression == "bytes" {
            "empty-direct"
        } else {
            "empty-iter"
        };
        let p = gate_fixtures::project(fixture, &source);
        let prepared = p.prepared().unwrap();
        // The contract names an empty range, so it grants no authority in
        // place of the slice's.
        let sidecar = "verifying \"borrow.rs\"; fn empty(bytes: &[u8]) -> i32 { requires bytes.len() == 0u64; views bytes[0..0]; ensures result == 0; }";
        ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
        assert!(
            ProgramVerificationSession::new_program_prepared(
                &sidecar.replace("bytes.len() == 0u64", "bytes.len() == 1u64"),
                &prepared
            )
            .is_err()
        );
    }
}

// A `match` on an `Option` a call returns, inside a `while` loop whose
// invariants the implicit preservation proves. Its variant test is lowered
// beside the live state, which may not invent the payload's witnesses, and
// its arms are split as the function's implicit tail splits them. Both used
// to stop the loop: the first with an internal error.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 6.2s in the parallel gate"]
fn rust_match_in_a_loop_body_is_split_by_the_implicit_preservation() {
    let p = gate_fixtures::project(
        "match-in-loop",
        include_str!("../design/charon-trial/gate-fixtures/match-in-loop/borrow.rs"),
    );
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\";
fn take(c: &mut C) -> Option<u32> {
    owns c.n;
    ensures old(c.n) == 0u32 implies result == Option<u32>::None and c.n == 0u32;
    ensures old(c.n) != 0u32 implies
        result == Option<u32>::Some(old(c.n) - 1u32) and c.n == old(c.n) - 1u32;
}
fn seen(n: u32) -> u32 {
    ensures result <= n;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k;
        invariant k <= n;
        invariant to_integer(seen) + to_integer(k) <= to_integer(n);
    }
}
";
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    // `n == 0` runs no pass, so a strict bound is false.
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("ensures result <= n;", "ensures result < n;"),
            &prepared
        )
        .is_err()
    );
}

const SLICE_SUM_SIDECAR: &str = include_str!("../examples/rust-iterators/sum.click");

// A loop's iterator is `iter` inside the loop and `loop(i).iter` anywhere,
// read through Rust's own methods. A library iterator is a value, so bare
// `iter` is that value and compares only for equality; `loop(i).iter` of a
// loop that advances no iterator names nothing.
#[test]
fn slice_iterator_is_read_as_iter_through_its_methods() {
    let p = Project::from_fixture("examples/rust-iterators");
    fs::write(p.root.join("borrow.click"), SLICE_SUM_SIDECAR).unwrap();
    // The sidecar itself verifies as the examples harness checks; each
    // spelling below is refused while it is parsed.
    let prepared = p.prepared().unwrap();
    for (from, to, refusal) in [
        (
            "invariant iter.len() <= bytes.len();",
            "invariant iter <= bytes.len();",
            "inside a loop, `iter` is the loop's iterator",
        ),
        (
            "have loop(0).iter.len() == 0u64;",
            "have loop(1).iter.len() == 0u64;",
            "loop 1 advances no iterator",
        ),
    ] {
        let invalid = SLICE_SUM_SIDECAR.replacen(from, to, 1);
        assert_ne!(invalid, SLICE_SUM_SIDECAR, "{from}");
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .expect("the spelling is refused");
        assert!(error.to_string().contains(refusal), "{error}");
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 36 s, over the gate's per-test budget (2026-10-06)"]
fn rust_slice_for_sum_verifies_and_expands() {
    let p = Project::new(include_str!("../examples/rust-iterators/sum.rs"));
    p.refresh().unwrap();
    assert_slice_iterator_artifact(&p);
    let prepared = p.prepared().unwrap();
    let sidecar =
        include_str!("../examples/rust-iterators/sum.click").replace("sum.rs", "borrow.rs");
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    let copied_iter = Project::new(
        &include_str!("../examples/rust-iterators/sum.rs")
            .replace("in bytes {", "in bytes.iter() {"),
    );
    copied_iter.refresh().unwrap();
    let copied_prepared = copied_iter.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &copied_prepared).unwrap();
    for invalid in [
        sidecar.replace(
            "ensures result == old(prefix",
            "ensures result + 1 == old(prefix",
        ),
        sidecar.replace(
            "decreases iter.len();",
            "decreases bytes.len() - iter.len();",
        ),
        sidecar.replace(
            "invariant iter.len() <= bytes.len();",
            "invariant iter.len() < bytes.len();",
        ),
        sidecar.replace("requires bytes.len() <= 1000u64;", ""),
    ] {
        assert_ne!(invalid, sidecar, "negative proof must change the sidecar");
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures result == old(prefix(bytes, bytes.len()));\n} ‸by {"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 29 s, over the gate's per-test budget (2026-10-06)"]
fn rust_slice_for_rejects_unsupported_iteration() {
    assert_native_boundary_proof(
        "pub fn bad(bytes: &[u8; 2]) { for &byte in bytes {} }",
        "verifying \"borrow.rs\"; fn bad(bytes: &[u8; 2]) { views bytes[0..2]; ensures 1 == 1; }",
    );

    assert_native_boundary_proof(
        "pub fn bad(bytes: &[u8]) { for &byte in bytes { continue; } }",
        "verifying \"borrow.rs\"; fn bad(bytes: &[u8]) { requires bytes.len() == 0u64; ensures 1 == 1; }",
    );

    assert_native_boundary_proof(
        "pub fn bad(bytes: &[u8]) { for &byte in bytes { break; } }",
        "verifying \"borrow.rs\"; fn bad(bytes: &[u8]) { requires bytes.len() == 0u64; ensures 1 == 1; }",
    );

    assert_native_boundary_proof(
        "pub fn bad(bytes: &[u8]) { 'outer: for &byte in bytes {} }",
        "verifying \"borrow.rs\"; fn bad(bytes: &[u8]) { requires bytes.len() == 0u64; ensures 1 == 1; }",
    );

    assert_native_boundary_proof(
        "pub fn bad(mut bytes: &[u8]) { for &byte in bytes {} }",
        "verifying \"borrow.rs\"; fn bad(bytes: &[u8]) { requires bytes.len() == 0u64; ensures 1 == 1; }",
    );

    assert_native_boundary_proof(
        "pub fn bad(mut bytes: &[u8]) { for byte in bytes.iter() {} }",
        "verifying \"borrow.rs\"; fn bad(bytes: &[u8]) { requires bytes.len() == 0u64; ensures 1 == 1; }",
    );

    assert_native_boundary_proof(
        "pub fn bad(bytes: &[u8]) { let iter = bytes.iter(); for byte in iter {} }",
        "verifying \"borrow.rs\"; fn bad(bytes: &[u8]) { requires bytes.len() == 0u64; ensures 1 == 1; }",
    );

    assert_native_boundary_proof(
        "pub fn bad(bytes: &mut [u8]) { for byte in bytes.iter() {} }",
        "verifying \"borrow.rs\"; fn bad(bytes: &mut [u8]) { requires bytes.len() == 0u64; ensures 1 == 1; }",
    );

    for source in [
        "pub fn bad(bytes: &[u8]) { for byte in bytes.iter().rev() {} }",
        "pub fn bad(bytes: &mut [u8]) { for byte in bytes.iter_mut() {} }",
        "pub fn bad(bytes: &mut [u8]) { for byte in bytes {} }",
    ] {
        let p = Project::new(source);
        let error = p.refresh().unwrap_err();
        assert!(error.contains("does not support type"), "{error}");
        assert!(!error.contains("panicked"), "{error}");
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 43 s, over the gate's per-test budget (2026-10-06)"]
fn rust_slice_iter_reference_sum_verifies_and_expands() {
    let source = include_str!("../examples/rust-iter-references/sum.rs");
    let sidecar =
        include_str!("../examples/rust-iter-references/sum.click").replace("sum.rs", "borrow.rs");
    // Shared references from both the implicit slice iterator and .iter()
    // have the same checked address and dereference semantics.
    for source in [source.to_string(), source.replace("bytes.iter()", "bytes")] {
        let p = Project::new(&source);
        p.refresh().unwrap();
        assert_slice_iterator_artifact(&p);
        let prepared = p.prepared().unwrap();
        ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
        for invalid in [
            sidecar.replace(
                "ensures to_integer(result) == old(prefix",
                "ensures to_integer(result) + 1 == old(prefix",
            ),
            sidecar.replace("requires bytes.len() <= 1000u64;", ""),
            sidecar.replace("views bytes[0..bytes.len()];", "views bytes[0..0];"),
            sidecar.replace(
                "decreases iter.len();",
                "decreases bytes.len() - iter.len();",
            ),
        ] {
            assert_ne!(invalid, sidecar, "negative proof must change the sidecar");
            assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
        }
        if source.contains(".iter()") {
            fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
            assert_cli(&p, &["profile"]);
            assert_cli(&p, &["audit", "expansion"]);
            assert_cli(
                &p,
                &[
                    "expand",
                    "--claim",
                    &p.claim(
                        "ensures to_integer(result) == old(prefix(bytes, bytes.len()));\n} ‸by {",
                    ),
                    "--in-place",
                ],
            );
            assert_cli(&p, &["verify"]);
        }
    }
    let p = Project::new("pub fn bad(bytes: &[u8]) { for byte in bytes.iter() { *byte = 0; } }");
    let error = p.refresh().unwrap_err();
    assert!(error.contains("cannot assign"), "{error}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_chunks_exact_remainder_metadata_and_bytes() {
    let source = "pub fn tail_len(bytes: &[u8], size: usize) -> usize { let chunks = bytes.chunks_exact(size); let tail = chunks.remainder(); tail.len() }
    pub fn tail_byte(bytes: &[u8]) -> u8 { let chunks = bytes.chunks_exact(2); let tail = chunks.remainder(); tail[0] }";
    let p = Project::new(source);
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\";
    fn tail_len(bytes: &[u8], size: usize) -> usize {
        requires size != 0u64;
        ensures result == bytes.len() % size;
    } by {
        have bytes.len() % size <= bytes.len();
        apply(click::integer::uint64_subtract_to_integer(bytes.len(), bytes.len() % size));
        have to_integer(bytes.len() - bytes.len() % size) <= to_integer(bytes.len());
        step_until(function.exit);
        close();
    }
    fn tail_byte(bytes: &[u8]) -> u8 {
        requires bytes.len() == 5u64; views bytes[0..5];
        ensures result == bytes[4];
    } by {
        have bytes.len() % 2u64 == 1u64;
        have bytes.len() - bytes.len() % 2u64 == 4u64;
        step_until(assignment(tail, 0).entry); step(); step();
        have tail.len() == 1u64;
        have tail.as_ptr() == bytes.as_ptr() + 4u64;
        step_until(function.exit);
        close();
    }";
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    for invalid in [
        sidecar.replace("requires size != 0u64;", ""),
        sidecar.replace("views bytes[0..5];", "views bytes[0..0];"),
        sidecar.replace("result == bytes[4]", "result == bytes[3]"),
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
}

/// A `ChunksExact` is held as its own fields, `v`, `rem` and `chunk_size`,
/// and a proof reads them: the remainder from what `chunks_exact` builds,
/// and a loop's count from what each `next()` leaves of `v`.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 12s in the parallel gate"]
fn chunks_exact_is_proved_from_its_fields() {
    let source = "pub fn tail_len(bytes: &[u8], size: usize) -> usize { let chunks = bytes.chunks_exact(size); let tail = chunks.remainder(); tail.len() }
    pub fn count(bytes: &[u8]) -> usize { let mut n = 0; for _chunk in bytes.chunks_exact(4) { n += 1; } n }";
    let p = Project::new(source);
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\";
    fn tail_len(bytes: &[u8], size: usize) -> usize {
        requires size != 0u64;
        ensures result == bytes.len() % size;
    } by {
        have bytes.len() % size <= bytes.len();
        apply(click::integer::uint64_subtract_to_integer(bytes.len(), bytes.len() % size));
        have to_integer(bytes.len() - bytes.len() % size) <= to_integer(bytes.len());
        step_until(function.exit);
        close();
    }
    fn count(bytes: &[u8]) -> usize {
        views bytes[0..bytes.len()];
        ensures to_integer(result) * 4 <= to_integer(bytes.len());
        ensures to_integer(bytes.len()) < to_integer(result) * 4 + 8;
    } by {
        step_until(loop(0).entry);
        loop {
            decreases iter.v.len();
            views bytes[0..bytes.len()];
            invariant iter.chunk_size == 4u64;
            invariant iter.v.len() <= bytes.len() - bytes.len() % 4u64;
            invariant iter.v.as_ptr() == bytes.as_ptr() + (bytes.len() - bytes.len() % 4u64 - iter.v.len());
            invariant to_integer(n) * 4 + to_integer(iter.v.len()) == to_integer(bytes.len()) - to_integer(bytes.len() % 4u64);
            initialize by {
                have bytes.len() % 4u64 <= bytes.len();
                have iter.v.len() == bytes.len() - bytes.len() % 4u64;
                have bytes.len() - bytes.len() % 4u64 - iter.v.len() == 0u64 by {
                    rewrite(bytes.len() - bytes.len() % 4u64, iter.v.len());
                    close();
                }
                have iter.v.as_ptr() == bytes.as_ptr() + (bytes.len() - bytes.len() % 4u64 - iter.v.len()) by {
                    rewrite(bytes.len() - bytes.len() % 4u64 - iter.v.len(), 0u64);
                    close();
                }
                close();
            }
            maintain by {
                if 4u64 <= iter.v.len() {
                    have to_integer(n) * 4 <= to_integer(bytes.len());
                    have bytes.len() % 4u64 <= bytes.len();
                    have to_integer(bytes.len() - bytes.len() % 4u64 - iter.v.len()) + 4 <= to_integer(bytes.len());
                    have to_integer((bytes.len() - bytes.len() % 4u64 - iter.v.len()) + 4u64) <= to_integer(bytes.len());
                    have to_integer(bytes.len() - bytes.len() % 4u64 - iter.v.len()) < to_integer(bytes.len());
                    have to_integer(bytes.len() - bytes.len() % 4u64 - iter.v.len()) + 4 <= 18446744073709551615;
                    have (bytes.as_ptr() + (bytes.len() - bytes.len() % 4u64 - iter.v.len())) + 4u64 == bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64 - iter.v.len()) + 4u64);
                    let taken = loop(0).head;
                    step_until(loop(0).back_edge);
                    have to_integer(iter.v.len()) == to_integer(at(taken, iter.v.len())) - 4;
                    have (bytes.len() - bytes.len() % 4u64 - at(taken, iter.v.len())) + 4u64 == bytes.len() - bytes.len() % 4u64 - iter.v.len();
                    have iter.v.as_ptr() == bytes.as_ptr() + (bytes.len() - bytes.len() % 4u64 - iter.v.len());
                    have to_integer(n) == to_integer(at(taken, n)) + 1;
                    have iter.v.len() < at(taken, iter.v.len());
                } else {
                    step(); step(); step();
                }
            }
        }
        have loop(0).iter.v.len() < 4u64;
        step_until(function.exit);
        close();
    }";
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    for invalid in [
        // Rust panics on a zero chunk size.
        sidecar.replace("requires size != 0u64;", ""),
        sidecar.replace(
            "result == bytes.len() % size",
            "result == bytes.len() / size",
        ),
        sidecar.replace(
            "ensures to_integer(bytes.len()) < to_integer(result) * 4 + 8;",
            "ensures to_integer(bytes.len()) < to_integer(result) * 4;",
        ),
        // Each `next()` yields one chunk, so the count goes up by one.
        sidecar.replace(
            "have to_integer(n) == to_integer(at(taken, n)) + 1;",
            "have to_integer(n) == to_integer(at(taken, n)) + 2;",
        ),
    ] {
        assert_ne!(invalid, sidecar);
        assert!(
            ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err(),
            "accepted {invalid}"
        );
    }
}

fn chunks_loop_project(by_reference: bool) -> (Project, String) {
    let source = include_str!("../examples/rust-chunks-exact/chunks.rs");
    let source = if by_reference {
        source
            .replace("let chunks =", "let mut chunks =")
            .replace("in chunks {", "in &mut chunks {")
            .replace("tail.len()", "chunks.remainder().len()")
    } else {
        source.to_string()
    };
    let sidecar = include_str!("../examples/rust-chunks-exact/chunks.click")
        .replace("chunks.rs", "borrow.rs");
    // The proof names the loop's iterator as `iter` and reads its fields,
    // so it is the same proof whether the loop consumes the iterator or
    // borrows it.
    let p = Project::new(&source);
    p.refresh().unwrap();
    (p, sidecar)
}

fn check_chunks_loop_claims(by_reference: bool) {
    let (p, sidecar) = chunks_loop_project(by_reference);
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    for invalid in [
        sidecar.replace(
            "ensures result == bytes.len() % 4u64;",
            "ensures result == bytes.len() % 4u64 + 1u64;",
        ),
        sidecar.replace("views bytes[0..bytes.len()];", "views bytes[0..0];"),
        sidecar.replace(
            "invariant iter.v.as_ptr() == bytes.as_ptr() + (bytes.len() - bytes.len() % 4u64 - iter.v.len());",
            "invariant iter.v.as_ptr() == bytes.as_ptr() + ((bytes.len() - bytes.len() % 4u64 - iter.v.len()) + 4u64);",
        ),
        sidecar.replace("bytes[k] == old(bytes[k])", "bytes[k] != old(bytes[k])"),
        // `next` moves `v` on by a chunk: that sum's bound is owed.
        sidecar.replace(
            "                have to_integer((bytes.len() - bytes.len() % 4u64 - iter.v.len()) + 4u64) <= to_integer(bytes.len());\n",
            "",
        ),
    ] {
        assert_ne!(invalid, sidecar, "negative proof must change the sidecar");
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
}

#[cfg(not(feature = "fast-gate"))]
fn check_chunks_loop_tools(by_reference: bool) {
    let (p, sidecar) = chunks_loop_project(by_reference);
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    assert_cli(
        &p,
        &["expand", "--claim", &p.claim("};\n} ‸by {"), "--in-place"],
    );
    assert_cli(&p, &["verify"]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 38 s, over the gate's per-test budget (2026-10-06)"]
fn rust_chunks_exact_loops_cover_input_and_preserve_bytes() {
    check_chunks_loop_claims(false);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 40 s, over the gate's per-test budget (2026-10-06)"]
fn rust_chunks_exact_borrowed_loops_cover_input_and_preserve_bytes() {
    check_chunks_loop_claims(true);
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 35 s, over the gate's per-test budget (2026-10-06)"]
fn rust_chunks_exact_owned_loop_tools_recheck_all_sites() {
    check_chunks_loop_tools(false);
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 34 s, over the gate's per-test budget (2026-10-06)"]
fn rust_chunks_exact_borrowed_loop_tools_recheck_all_sites() {
    check_chunks_loop_tools(true);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_chunks_exact_boundaries_and_full_width_sizes() {
    let p = Project::new(
        "pub fn length(bytes: &[u8], size: usize) -> usize { let chunks = bytes.chunks_exact(size); chunks.remainder().len() }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    for (length, size) in [
        (0u64, 4u64),
        (8, 4),
        (5, 4),
        (3, 4),
        (5, 1),
        (5, 4294967296),
        (5, 9223372036854775808),
        (5, u64::MAX),
    ] {
        let sidecar = format!(
            "{LIBRARY_CHUNKS} verifying \"borrow.rs\"; fn length(bytes: &[u8], size: usize) -> usize {{ requires bytes.len() == {length}u64; requires size == {size}u64; ensures result == {}u64; }} by {{ step_until(function.exit); close(); }}",
            length % size
        );
        ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    }
    for length in [0, 5] {
        let sidecar = format!(
            "{LIBRARY_CHUNKS} verifying \"borrow.rs\"; fn length(bytes: &[u8], size: usize) -> usize {{ requires bytes.len() == {length}u64; requires size == 0u64; ensures result == 0u64; }}"
        );
        let error = ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
            .err()
            .expect("zero size must fail");
        assert!(
            error.message().contains("Rust chunks_exact panic check"),
            "{}",
            error.message()
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_chunks_exact_evaluates_size_once_and_keeps_shadowed_iterators_distinct() {
    let p = Project::new("pub fn size(p: &mut i32) -> usize { *p = *p + 1; 4 }
    pub fn length(bytes: &[u8], p: &mut i32) -> usize { let chunks = bytes.chunks_exact(size(p)); chunks.remainder().len() }
    pub fn shadow(bytes: &[u8]) -> usize { let chunks = bytes.chunks_exact(4); let tail = chunks.remainder(); let chunks = tail.chunks_exact(1); chunks.remainder().len() }");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = format!("{LIBRARY_CHUNKS} verifying \"borrow.rs\";
    fn size(p: &mut i32) -> usize {{ requires *p == 0; owns *p; ensures *p == 1; ensures result == 4u64; }}
    fn length(bytes: &[u8], p: &mut i32) -> usize {{ requires bytes.len() == 5u64; requires *p == 0; owns *p; ensures *p == 1; ensures result == 1u64; }} by {{
        step_until(function.exit);
        close();
    }}
    fn shadow(bytes: &[u8]) -> usize {{ requires bytes.len() == 5u64; ensures result == 0u64; }} by {{
        step_until(assignment(tail, 0).entry); step(); step();
        have tail.len() == 1u64;
        step_until(function.exit);
        close();
    }}");
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.message()));
    let artifact = prepared.export();
    let function = artifact
        .functions
        .iter()
        .find(|f| f.name == "length")
        .unwrap();
    assert_eq!(function.mir.as_ref().unwrap().blocks.iter().filter(|b| matches!(&b.terminator, click::languages::rust::schema::MirTerminator::Call { function, .. } if function.source_name() == Some("size"))).count(), 1);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 15 s, over the gate's per-test budget (2026-10-06)"]
fn rust_chunks_exact_rejects_writes_and_unsupported_iterator_protocols() {
    assert_native_boundary_proof(
        "pub fn bad(bytes: &[u8]) { let chunks = bytes.chunks_exact(4); let copy = chunks; }",
        "verifying \"borrow.rs\"; fn bad(bytes: &[u8]) { requires bytes.len() == 5u64; ensures 1 == 1; }",
    );

    for (source, diagnostic) in [
        (
            "pub fn bad(bytes: &[u8]) { for chunk in bytes.chunks_exact(4) { chunk[0] = 0; } }",
            "cannot assign",
        ),
        (
            "pub fn bad(bytes: &[u8]) { let chunks = bytes.chunks_exact(4); let tail = chunks.remainder(); tail[0] = 0; }",
            "cannot assign",
        ),
        (
            "pub fn bad(bytes: &mut [u8]) { let chunks = bytes.chunks_exact_mut(4); }",
            "does not support type",
        ),
        (
            "pub fn bad(bytes: &[u8]) { for chunk in bytes.chunks_exact(4).rev() {} }",
            "does not support type",
        ),
        (
            "pub fn bad(bytes: &[u8]) { let mut chunks = bytes.chunks_exact(4); let item = chunks.next(); }",
            "typed Option dispatch",
        ),
        (
            "pub fn bad(bytes: &[u8]) { let chunks = bytes.chunks_exact(4); for chunk in chunks {} chunks.remainder(); }",
            "moved value",
        ),
    ] {
        let p = Project::new(source);
        let error = p.refresh().unwrap_err();
        assert!(error.contains(diagnostic), "{error}");
        assert!(!error.contains("panicked"), "{error}");
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_integer_from_preserves_native_unsigned_values() {
    let p = Project::new(
        "pub fn byte(x: u8) -> u32 { u32::from(x) }
        pub fn half(x: u8) -> u16 { u16::from(x) }
        pub fn word(x: u16) -> u32 { <u32 as From<u16>>::from(x) }
        pub fn size(x: u16) -> usize { usize::from(x) }
        pub fn identity(x: u16) -> u16 { u16::from(x) }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\";
        fn byte(x: u8) -> u32 { ensures result == x as u32; }
        fn half(x: u8) -> u16 { ensures result as u32 == x as u32; }
        fn word(x: u16) -> u32 { ensures result == x as u32; }
        fn size(x: u16) -> usize { ensures result == x as usize; }
        fn identity(x: u16) -> u16 { ensures result == x; }";
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &sidecar.replace("result == x as u32", "result == x as u32 + 1u32"),
            &prepared,
        )
        .is_err()
    );
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    assert_cli(&p, &["audit", "expansion"]);
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("fn word(x: u16) -> u32 { ‸ensures result == x as u32; }"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn rust_integer_from_evaluates_nested_calls_once_in_order() {
    let p = Project::new(
        "pub fn next(p: &mut i32) -> u8 { *p += 1; *p as u8 }
        pub fn pair(p: &mut i32) -> u32 { u32::from(next(p)) * 256 + u32::from(next(p)) }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\";
        fn next(p: &mut i32) -> u8 { requires 0 <= *p and *p <= 1; owns *p;
            ensures *p == old(*p) + 1; ensures result as u32 == (*p as u32 & 255u32);
        }
        fn pair(p: &mut i32) -> u32 { requires *p == 0; owns *p;
            ensures *p == 2; ensures result == 258u32;
        }";
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn rust_u16_casts_truncate_and_shifts_keep_sixteen_bits() {
    let p = Project::new(
        "pub fn low(x: usize) -> u16 { x as u16 }
        pub fn signed(x: i32) -> u16 { x as u16 }
        pub fn byte(x: u16) -> u8 { x as u8 }
        pub fn invert(x: u16) -> u16 { !x }
        pub fn shift(x: u16, count: usize) -> u16 { x << count }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\";
        fn low(x: usize) -> u16 { ensures result as u32 == (x as u32 & 65535u32); }
        fn signed(x: i32) -> u16 { ensures result as u32 == (x as u32 & 65535u32); }
        fn byte(x: u16) -> u8 { ensures result as u32 == (x as u32 & 255u32); }
        fn invert(x: u16) -> u16 { ensures result as u32 == (~(x as u32) & 65535u32); }
        fn shift(x: u16, count: usize) -> u16 { requires count < 16u64;
            ensures result as u32 == ((x as u32 << count as u32) & 65535u32);
        }";
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    for count in [16, 4294967296u64, u64::MAX] {
        let invalid = sidecar.replace(
            "requires count < 16u64;",
            &format!("requires count == {count}u64;"),
        );
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .unwrap();
        assert!(
            error.message().contains("Rust shl panic check"),
            "{}",
            error.message()
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 16 s, over the gate's per-test budget (2026-10-06)"]
fn rust_u16_arithmetic_checks_its_own_width() {
    let p = Project::new(
        "pub fn add(x: u16) -> u16 { x + 1 }
        pub fn sub(x: u16) -> u16 { x - 1 }
        pub fn mul(x: u16) -> u16 { x * 3 }
        pub fn div(x: u16, d: u16) -> u16 { x / d }
        pub fn rem(x: u16, d: u16) -> u16 { x % d }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = "verifying \"borrow.rs\";
        fn add(x: u16) -> u16 { requires x <= 65534; ensures result as u32 == x as u32 + 1u32; }
        fn sub(x: u16) -> u16 { requires 1 <= x; ensures result as u32 == x as u32 - 1u32; }
        fn mul(x: u16) -> u16 { requires x <= 21845; ensures result as u32 == x as u32 * 3u32; } by { have 0 <= (x as i32) * 3 by { deduce(0 <= x, x <= 21845); } have (x as i32) * 3 <= 65535 by { deduce(0 <= x, x <= 21845); } step_until(function.exit); close(); }
        fn div(x: u16, d: u16) -> u16 { requires 0 < d; ensures result as u32 == x as u32 / d as u32; } by {
            have 1u32 <= (d as u32);
            have (x as u32) <= 65535u32;
            have (d as u32) != 0u32;
            have 1 <= to_integer(d as u32);
            have to_integer(d as u32) != 0;
            have to_integer(x as u32) <= 65535;
            have to_integer(x as u32) <= 65535 * to_integer(d as u32);
            apply(click::integer::uint32_divide_to_integer(x as u32, d as u32));
            apply(click::integer::positive_divisor_quotient_upper(to_integer(x as u32), to_integer(d as u32), 65535));
            have (x as u32) / (d as u32) <= 65535u32;
            step_until(function.exit);
            close();
        }
        fn rem(x: u16, d: u16) -> u16 { requires 0 < d; ensures result as i32 == x as i32 % d as i32; }";
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    for (operator, input, divisor, label) in [
        ("+", 65535, 1, "Rust add panic check"),
        ("-", 0, 1, "Rust sub panic check"),
        ("*", 21846, 3, "Rust mul panic check"),
        ("/", 5, 0, "division by zero"),
        ("%", 5, 0, "division by zero"),
    ] {
        let p = Project::new(&format!(
            "pub fn bad(x: u16, d: u16) -> u16 {{ x {operator} d }}"
        ));
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        let sidecar = format!(
            "verifying \"borrow.rs\"; fn bad(x: u16, d: u16) -> u16 {{ requires x == {input}; requires d == {divisor}; ensures result == 0; }}"
        );
        let error = ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
            .err()
            .unwrap();
        assert!(error.message().contains(label), "{}", error.message());
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live compiler/extraction checks measured at 10–20 s"]
fn rust_integer_from_rejects_other_conversions_and_shadowed_methods() {
    assert_native_boundary_proof(
        "pub fn widen(x: u8) -> u64 { u64::from(x) }",
        "verifying \"borrow.rs\"; fn widen(x: u8) -> u64 { ensures result == x as u64; }",
    );
    for (source, diagnostic) in [
        (
            "pub fn bad(x: bool) -> u8 { u8::from(x) }",
            "integer From implementation/type mismatch",
        ),
        ("pub fn bad(x: u32) -> u16 { u16::from(x) }", "From<u32>"),
        (
            "pub fn bad(x: u8) -> u128 { u128::from(x) }",
            "integer width",
        ),
        // `into` is the std `Into` trait's generic method; its trait bound is
        // refused before the call itself.
        (
            "pub fn bad(x: u8) -> u32 { x.into() }",
            "trait bound other than Fn or a crate trait",
        ),
        (
            "pub struct Word { x: u32 } impl Word { pub fn from(x: u8) -> u32 { 99 } } pub fn bad(x: u8) -> u32 { Word::from(x) }",
            "nested or disambiguated source items",
        ),
    ] {
        let p = Project::new(source);
        let error = p.refresh().unwrap_err();
        assert!(error.contains(diagnostic), "{error}");
        assert!(!error.contains("panicked"), "{error}");
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 6s in the parallel gate"]
fn rust_u16_accumulator_fields_and_references_preserve_authority() {
    let p = Project::new(include_str!(
        "../examples/rust-integer-conversions/accumulator.rs"
    ));
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = include_str!("../examples/rust-integer-conversions/accumulator.click")
        .replace("accumulator.rs", "borrow.rs");
    ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).unwrap();
    for invalid in [
        sidecar.replace("ensures state.a == 254;", "ensures state.a == 255;"),
        sidecar.replace("owns state.a;", "views state.a;"),
        sidecar.replace("owns state.b;", ""),
        sidecar.replace("views *value;", "views value[0..0];"),
        sidecar.replace(
            "ensures state.b == old(state.b);",
            "ensures state.b != old(state.b);",
        ),
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures state.b == old(state.b);\n} ‸by {"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}

#[path = "rust_import/parity.rs"]
mod parity;

#[path = "rust_import/array_lengths.rs"]
mod array_lengths;
#[path = "rust_import/array_values.rs"]
mod array_values;
#[path = "rust_import/assignment_order.rs"]
mod assignment_order;
#[path = "rust_import/bool_references.rs"]
mod bool_references;
#[path = "rust_import/capturing_closures.rs"]
mod capturing_closures;
#[path = "rust_import/closures.rs"]
mod closures;
#[path = "rust_import/core_methods.rs"]
mod core_methods;
#[cfg(not(feature = "fast-gate"))]
#[path = "rust_import/destructor_effects.rs"]
mod destructor_effects;
#[path = "rust_import/early_exits.rs"]
mod early_exits;
#[path = "rust_import/enum_bytes.rs"]
mod enum_bytes;
#[path = "rust_import/enumerate.rs"]
mod enumerate;
#[path = "rust_import/expression_temporaries.rs"]
mod expression_temporaries;
#[path = "rust_import/extern_functions.rs"]
mod extern_functions;
#[path = "rust_import/function_pointers.rs"]
mod function_pointers;
#[path = "rust_import/generic_layouts.rs"]
mod generic_layouts;
#[path = "rust_import/generic_methods.rs"]
mod generic_methods;
#[path = "rust_import/generic_traits.rs"]
mod generic_traits;
#[path = "rust_import/impl_fn.rs"]
mod impl_fn;
#[path = "rust_import/inclusive_ranges.rs"]
mod inclusive_ranges;
#[cfg(not(feature = "fast-gate"))]
#[path = "rust_import/inline_records.rs"]
mod inline_records;
#[path = "rust_import/integer_widths.rs"]
mod integer_widths;
#[path = "rust_import/loop_control.rs"]
mod loop_control;
#[path = "rust_import/moved_capture.rs"]
mod moved_capture;
#[path = "rust_import/owned_drop.rs"]
mod owned_drop;
#[path = "rust_import/panics.rs"]
mod panics;
#[path = "rust_import/parameterized_contracts.rs"]
mod parameterized_contracts;
#[path = "rust_import/ranges.rs"]
mod ranges;
#[path = "rust_import/record_drop.rs"]
mod record_drop;
#[path = "rust_import/recursive_dispatch.rs"]
mod recursive_dispatch;
#[path = "rust_import/refusals.rs"]
mod refusals;
#[path = "rust_import/scalar_slices.rs"]
mod scalar_slices;
#[path = "rust_import/signed_arithmetic.rs"]
mod signed_arithmetic;
#[path = "rust_import/struct_vectors.rs"]
mod struct_vectors;
#[path = "rust_import/trait_methods.rs"]
mod trait_methods;
#[path = "rust_import/trait_objects.rs"]
mod trait_objects;
#[path = "rust_import/tuples.rs"]
mod tuples;
#[path = "rust_import/user_iterators.rs"]
mod user_iterators;
#[cfg(not(feature = "fast-gate"))]
#[path = "rust_import/value_sizes.rs"]
mod value_sizes;
#[path = "rust_import/vector_fields.rs"]
mod vector_fields;

#[path = "rust_import/loop_headers.rs"]
mod loop_headers;

#[path = "rust_import/slice_into_iteration.rs"]
mod slice_into_iteration;

#[path = "rust_import/split_slices.rs"]
mod split_slices;

#[path = "rust_import/call_selectors.rs"]
mod call_selectors;

#[path = "rust_import/chunk_proof.rs"]
mod chunk_proof;

#[path = "rust_import/iterator_proof.rs"]
mod iterator_proof;

#[path = "rust_import/retirement.rs"]
mod retirement;

#[path = "rust_import/adler2_trial.rs"]
mod adler2_trial;

#[path = "rust_import/crate_inputs.rs"]
mod crate_inputs;

#[path = "rust_import/adler2_helpers.rs"]
mod adler2_helpers;

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn split_gate_fixture_tools_recheck_certificates() {
    let p = gate_fixtures::project(
        "split",
        &fs::read_to_string(gate_fixtures::root().join("split/borrow.rs")).unwrap(),
    );
    let proof =
        include_str!("../examples/rust-split-at/split.click").replace("split.rs", "borrow.rs");
    fs::write(p.root.join("borrow.click"), proof).unwrap();
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    for claim in [
        "ensures result == mid;",
        "ensures result == bytes.len() - mid;",
        "ensures result == bytes[0];",
        "ensures result == bytes[mid];",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn arrays_gate_fixture_tools_recheck_certificates() {
    let p = gate_fixtures::project(
        "arrays",
        &fs::read_to_string(gate_fixtures::root().join("arrays/borrow.rs")).unwrap(),
    );
    let proof =
        include_str!("../examples/rust-arrays/arrays.click").replace("arrays.rs", "borrow.rs");
    fs::write(p.root.join("borrow.click"), proof).unwrap();
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    for claim in [
        "ensures result == bytes[index];",
        "ensures words[index] == value;",
        "ensures result == values[index];",
        "ensures result == bytes[0];",
        "ensures words[1] == 7u32;",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn usize_gate_fixture_tools_recheck_certificates() {
    let p = gate_fixtures::project(
        "usize",
        &fs::read_to_string(gate_fixtures::root().join("usize/borrow.rs")).unwrap(),
    );
    let proof = include_str!("../examples/rust-usize/arithmetic.click")
        .replace("arithmetic.rs", "borrow.rs");
    fs::write(p.root.join("borrow.click"), proof).unwrap();
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    for claim in [
        "ensures result == x + y;\n} ‸by {",
        "ensures result == 9223372036854775808u64;",
        "ensures result == 1u64;",
        "ensures result == bytes[1];",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: whole-example proof-tool rechecks"]
fn loops_gate_fixture_tools_recheck_certificates() {
    let p = gate_fixtures::project(
        "loops",
        &fs::read_to_string(gate_fixtures::root().join("loops/borrow.rs")).unwrap(),
    );
    let proof = include_str!("../examples/rust-loops/loops.click").replace("loops.rs", "borrow.rs");
    fs::write(p.root.join("borrow.click"), proof).unwrap();
    assert_rust_loop_condition_has_no_generated_local(&p, "walk");
    assert_cli(&p, &["profile"]);
    assert_cli(&p, &["audit", "expansion"]);
    for claim in [
        "fn count(n: i32) -> i32 {\n    requires n >= 0;\n    ensures result == n;\n} ‸by {",
        "fn accumulate(n: i32, value: i32) -> i32 {\n    requires n >= 0;\n    requires value == 1;\n    ensures result == n;\n} ‸by {",
        "ensures result == bytes.len();\n} ‸by {",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}

#[path = "rust_import/gate_fixtures.rs"]
mod gate_fixtures;

/// A reborrow stays live across a call. Click trusts rustc's borrow check,
/// so the call needs only the authority the callee's contract names, and the
/// caller sees the callee's write through both the child and the parent.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 5.0s in the parallel gate"]
fn rust_reborrow_stays_live_across_a_call() {
    let source =
        include_str!("../design/charon-trial/gate-fixtures/reference-across-call/borrow.rs");
    let p = gate_fixtures::project("reference-across-call", source);
    let prepared = p.prepared().unwrap();
    let proof = "verifying \"borrow.rs\";\nfn bump(value: &mut i32) { requires *value < 2147483647; ensures *value == old(*value) + 1; }\nfn bump_through_child(parent: &mut i32) { requires *parent < 2147483645; ensures *parent == old(*parent) + 3; }\n";
    ProgramVerificationSession::new_program_prepared(proof, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.message()));
    for invalid in [
        proof.replace("old(*parent) + 3", "old(*parent) + 2"),
        // A contract that grants no authority over the referent cannot lend
        // it to the call.
        proof.replace(
            "fn bump_through_child(parent: &mut i32) {",
            "fn bump_through_child(parent: &mut i32) { views parent[0..0];",
        ),
    ] {
        assert_ne!(invalid, proof);
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: scalar local aliases with checked proof expansion"]
fn rust_scalar_reference_aliases_preserve_updates_and_parent_reuse() {
    let source = include_str!("../design/charon-trial/gate-fixtures/scalar-aliases/borrow.rs");
    let p = gate_fixtures::project("scalar-aliases", source);
    let proof = "verifying \"borrow.rs\";\nfn alias_update(parent: &mut i32) { owns *parent; ensures *parent == 8; }\nfn alias_caller(value: &mut i32) { owns *value; ensures *value == 8; }\n";
    fs::write(p.root.join("borrow.click"), proof).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(proof, &prepared).unwrap();
    for invalid in [
        proof.replacen("ensures *parent == 8;", "ensures *parent == 7;", 1),
        proof.replacen("owns *parent;", "views *parent;", 1),
        proof.replacen("owns *value;", "views *value;", 1),
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures *parent == 8; }"),
            "--in-place",
        ],
    );
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures *value == 8; }"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
    assert_eq!(
        fs::read_to_string(p.root.join("borrow.rs")).unwrap(),
        source
    );
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: scalar read-ending borrows with checked proof expansion"]
fn rust_scalar_reference_read_ending_preserves_read_value_and_parent_reuse() {
    let source = include_str!("../design/charon-trial/gate-fixtures/scalar-read-end/borrow.rs");
    let p = gate_fixtures::project("scalar-read-end", source);
    let proof = "verifying \"borrow.rs\";\nfn read_before_reuse(parent: &mut i32) -> i32 { owns *parent; requires *parent == 4; ensures result == 4; ensures *parent == 8; }\nfn read_caller(parent: &mut i32) -> i32 { owns *parent; requires *parent == 4; ensures result == 4; ensures *parent == 8; }\n";
    fs::write(p.root.join("borrow.click"), proof).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(proof, &prepared).unwrap();
    for invalid in [
        proof.replacen("ensures result == 4;", "ensures result == 8;", 1),
        proof.replacen("ensures *parent == 8;", "ensures *parent == 4;", 1),
        proof.replacen("owns *parent;", "views *parent;", 1),
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("fn read_before_reuse(parent: &mut i32) -> i32 { owns *parent; requires *parent == 4; ‸ensures result == 4; ensures *parent == 8; }"),
            "--in-place",
        ],
    );
    assert_cli(
        &p,
        &["expand", "--claim", &p.claim("fn read_caller(parent: &mut i32) -> i32 { owns *parent; requires *parent == 4; ‸ensures result == 4; ensures *parent == 8; }"), "--in-place"],
    );
    assert_cli(&p, &["verify"]);
    assert_eq!(
        fs::read_to_string(p.root.join("borrow.rs")).unwrap(),
        source
    );
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: explicit nested source borrow endings with checked expansion"]
fn rust_nested_scalar_borrows_end_explicitly_at_shared_and_separate_frontiers() {
    let source = include_str!("../design/charon-trial/gate-fixtures/scalar-nested-ends/borrow.rs");
    let p = gate_fixtures::project("scalar-nested-ends", source);
    let proof = "verifying \"borrow.rs\";\nfn shared_frontier(parent: &mut i32) { owns *parent; ensures *parent == 8; }\nfn separate_frontiers(parent: &mut i32) { owns *parent; ensures *parent == 9; }\nfn nested_caller(parent: &mut i32) { owns *parent; ensures *parent == 8; }\n";
    fs::write(p.root.join("borrow.click"), proof).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(proof, &prepared).unwrap();
    for invalid in [
        proof.replacen("ensures *parent == 8;", "ensures *parent == 7;", 1),
        proof.replace("ensures *parent == 9;", "ensures *parent == 8;"),
        proof.replacen("owns *parent;", "views *parent;", 1),
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
    for claim in [
        "fn shared_frontier(parent: &mut i32) { owns *parent; ‸ensures *parent == 8; }",
        "ensures *parent == 9; }",
        "fn nested_caller(parent: &mut i32) { owns *parent; ‸ensures *parent == 8; }",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
    assert_eq!(
        fs::read_to_string(p.root.join("borrow.rs")).unwrap(),
        source
    );
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: scalar borrows across branches with checked expansion"]
fn rust_scalar_borrow_stays_live_through_both_branch_arms_and_ends_at_join() {
    let source = include_str!("../design/charon-trial/gate-fixtures/scalar-branches/borrow.rs");
    let p = gate_fixtures::project("scalar-branches", source);
    let proof = "verifying \"borrow.rs\";\nfn branch_update(parent: &mut i32, choose: bool) { owns *parent; ensures *parent == (if choose { 8 } else { 10 }); }\nfn nested_branch_update(parent: &mut i32, choose: bool) { owns *parent; ensures *parent == (if choose { 9 } else { 11 }); }\nfn branch_caller(parent: &mut i32, choose: bool) { owns *parent; ensures *parent == (if choose { 8 } else { 10 }); }\n";
    fs::write(p.root.join("borrow.click"), proof).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(proof, &prepared).unwrap();
    for invalid in [
        proof.replacen(
            "if choose { 8 } else { 10 }",
            "if choose { 7 } else { 9 }",
            1,
        ),
        proof.replace("if choose { 9 } else { 11 }", "if choose { 8 } else { 10 }"),
        proof.replacen("owns *parent;", "views *parent;", 1),
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
    for claim in [
        "fn branch_update(parent: &mut i32, choose: bool) { owns *parent; ‸ensures *parent == (if choose { 8 } else { 10 }); }",
        "ensures *parent == (if choose { 9 } else { 11 }); }",
        "fn branch_caller(parent: &mut i32, choose: bool) { owns *parent; ‸ensures *parent == (if choose { 8 } else { 10 }); }",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
    assert_eq!(
        fs::read_to_string(p.root.join("borrow.rs")).unwrap(),
        source
    );
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: fully closed arm-local scalar borrows with checked expansion"]
fn rust_arm_local_borrows_close_without_escaping_before_the_join() {
    let source = include_str!("../design/charon-trial/gate-fixtures/scalar-arm-scopes/borrow.rs");
    let p = gate_fixtures::project("scalar-arm-scopes", source);
    let proof = "verifying \"borrow.rs\";\nfn scoped_update(parent: &mut i32, choose: bool) { owns *parent; ensures *parent == (if choose { 8 } else { 10 }); }\nfn nested_scopes(parent: &mut i32, choose: bool, inner: bool) { owns *parent; ensures *parent == (if choose { if inner { 9 } else { 11 } } else { 12 }); }\nfn scoped_caller(parent: &mut i32, choose: bool) { owns *parent; ensures *parent == (if choose { 8 } else { 10 }); }\n";
    fs::write(p.root.join("borrow.click"), proof).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(proof, &prepared).unwrap();
    for invalid in [
        proof.replacen(
            "if choose { 8 } else { 10 }",
            "if choose { 7 } else { 9 }",
            1,
        ),
        proof.replace("if inner { 9 } else { 11 }", "if inner { 8 } else { 10 }"),
        proof.replacen("owns *parent;", "views *parent;", 1),
    ] {
        assert!(ProgramVerificationSession::new_program_prepared(&invalid, &prepared).is_err());
    }
    for claim in [
        "fn scoped_update(parent: &mut i32, choose: bool) { owns *parent; ‸ensures *parent == (if choose { 8 } else { 10 }); }",
        "ensures *parent == (if choose { if inner { 9 } else { 11 } } else { 12 }); }",
        "fn scoped_caller(parent: &mut i32, choose: bool) { owns *parent; ‸ensures *parent == (if choose { 8 } else { 10 }); }",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
    assert_eq!(
        fs::read_to_string(p.root.join("borrow.rs")).unwrap(),
        source
    );
}

#[cfg(not(feature = "fast-gate"))]
/// One crate unit in a project, read from an external tree in place: both
/// adler2 sidecars, which lock the crate with different roots on their own,
/// verify against one extraction of the union of their roots.
#[test]
#[ignore = "requires the separately built pinned Charon/compiler"]
fn charon_project_crate_unit_serves_every_sidecar_of_the_crate() {
    let trial = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("design/adler32/project/adler2");
    let upstream =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("design/adler32/vendor/adler2-2.0.1");
    let root = std::env::temp_dir().join(format!("click-rust-project-unit-{}", std::process::id()));
    let crate_root = root.join("vendor/adler2-2.0.1");
    fs::create_dir_all(crate_root.join("src")).unwrap();
    fs::create_dir_all(root.join("proofs")).unwrap();
    for file in ["src/lib.rs", "src/algo.rs"] {
        fs::copy(upstream.join(file), crate_root.join(file)).unwrap();
    }
    for sidecar in ["helpers.click", "restoration.click"] {
        let proof = fs::read_to_string(trial.join(sidecar)).unwrap().replace(
            "verifying \"../../vendor/adler2-2.0.1/src/lib.rs\";",
            "verifying \"../vendor/adler2-2.0.1/src/lib.rs\";",
        );
        fs::write(root.join("proofs").join(sidecar), proof).unwrap();
    }
    fs::write(
        root.join("proofs/click.project.json"),
        serde_json::json!({"units": {"adler2": {
            "language": "rust",
            "root": "../vendor/adler2-2.0.1",
            "crate": {"name": "adler2", "edition": "2021", "features": ["std"],
                "roots": ["adler2::adler32_slice", "adler2::Adler32::from_checksum"],
                "files": ["src/lib.rs", "src/algo.rs"]},
            "sources": {"src/lib.rs": {}}
        }}})
        .to_string(),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_click"))
        .args(["capture"])
        .arg(root.join("proofs"))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(fs::read_dir(crate_root.join("src")).unwrap().count(), 2);
    for sidecar in ["helpers.click", "restoration.click"] {
        let output = Command::new(env!("CARGO_BIN_EXE_click"))
            .arg("verify")
            .arg(root.join("proofs").join(sidecar))
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{sidecar}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let _ = fs::remove_dir_all(&root);
}

#[cfg(not(feature = "fast-gate"))]
#[path = "rust_import/frontend.rs"]
mod installed_frontend;

const COUNTDOWN_SIDECAR: &str =
    include_str!("fixtures/rust-verification/recursive-countdown/r.click");

fn countdown_project() -> Project {
    let p = Project::from_fixture("tests/fixtures/rust-verification/recursive-countdown");
    fs::write(p.root.join("borrow.click"), COUNTDOWN_SIDECAR).unwrap();
    p
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn rust_recursive_countdown_ranks_checked_temporaries() {
    let p = countdown_project();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(COUNTDOWN_SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error}"));
}

#[test]
fn rust_recursive_countdown_refuses_unchanged_argument() {
    let p = countdown_project();
    let prepared = p.prepared().unwrap();
    let invalid = COUNTDOWN_SIDECAR.replace("fn countdown(", "fn unchanged(");
    let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
        .err()
        .expect("unchanged recursion must not certify termination")
        .to_string();
    assert!(error.contains("decreas"), "{error}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: checked proof expansion"]
fn rust_recursive_countdown_expansion_checks_without_search() {
    let p = countdown_project();
    let prepared = p.prepared().unwrap();
    let countdown = "ensures result == 0i32";
    let claim = claims::claim_prepared(COUNTDOWN_SIDECAR, &prepared, countdown);
    let expanded = click::surface::expand_program_prepared_claim_source_by_label(
        COUNTDOWN_SIDECAR,
        &prepared,
        &claim,
    )
    .unwrap_or_else(|error| panic!("{error}"));
    let claim = claims::claim_prepared(&expanded, &prepared, countdown);
    click::surface::without_implicit_solve_for_claim(&claim, || {
        ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
            .map(|_| ())
            .map_err(|error| error.to_string())
    })
    .unwrap_or_else(|error| panic!("{error}\n{expanded}"));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: selected stack transport expansion and cold replay"]
fn charon_stack_transport_repairs_expand_and_replay() {
    for (directory, sidecar, function) in [
        (
            "recursive-drop",
            "list.click",
            "__rust_q_I14_recursive_drop_T36___rust_q_I14_recursive_drop_I5_Stack_I3_pop",
        ),
        (
            "generic-stack",
            "stack.click",
            "__rust_q_I13_generic_stack_T40___rust_q_I13_generic_stack_I5_Stack_A1_T_I3_pop",
        ),
        (
            "generic-container",
            "container.click",
            "__rust_q_I17_generic_container_T44___rust_q_I17_generic_container_I5_Stack_A1_T_I3_pop",
        ),
    ] {
        if std::env::var("CLICK_STACK_REPAIR_CASE").is_ok_and(|selected| selected != directory) {
            continue;
        }
        let fixture = format!("design/charon-trial/{directory}");
        let source = fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join(&fixture)
                .join(sidecar),
        )
        .unwrap();
        let p = Project::from_fixture(&fixture);
        fs::write(p.root.join("borrow.click"), &source).unwrap();
        let prepared = p.prepared().unwrap();
        click::surface::with_proof_trace(function, || {
            ProgramVerificationSession::new_program_prepared(&source, &prepared).unwrap_or_else(
                |error| {
                    panic!(
                        "{directory}: {}\n{}",
                        error.report(),
                        error.trace_context_report().unwrap_or_default()
                    )
                },
            );
        });
        // The grouped proof of `pop`, the only `pop` in each sidecar.
        let start = source.find("    fn pop(&mut self)").unwrap();
        let by = start + source[start..].find("\n    } by {").unwrap() + "\n    } ".len();
        let claim =
            claims::claim_prepared(&source, &prepared, &format!("{}‸by {{", &source[start..by]));
        let expanded = click::surface::expand_program_prepared_claim_source_by_label(
            &source, &prepared, &claim,
        )
        .unwrap_or_else(|error| panic!("{directory}: {}", error.report()));
        click::surface::without_implicit_solve_for_claim(&claim, || {
            ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
                .map(|_| ())
                .map_err(|error| error.report())
        })
        .unwrap_or_else(|error| panic!("{directory}: {error}\n{expanded}"));
        // Both recursive calls need the payload that unpacking the link
        // named. The executable enum projection has no proof spelling.
        if directory == "generic-stack" {
            for proof in [
                "decreases rest;\n    } ‸by {",
                "listed(rest.values, x) implies Destruct::ready<T>(x) };\n    } ‸by {",
                "requires Destruct::ready<T>(x);\n} ‸by {",
            ] {
                assert_cli(&p, &["expand", "--claim", &p.claim(proof)]);
            }
        }
    }
}

/// A slice is one argument of a pure-function call: the parameter, the
/// parameter at another point, or `slice::from_raw_parts(p, n)`. Passing a
/// pointer and a length as two arguments is refused, and a printed call
/// writes the slice as one argument again.
#[cfg(not(feature = "fast-gate"))]
#[test]
fn rust_pure_function_slice_arguments_are_one_value() {
    let p = Project::new("pub fn first(bytes: &[u8]) -> u8 { bytes[0] }\n");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = |proof: &str| {
        format!(
            "import click::rust::slice;\nverifying \"borrow.rs\";\n\
             function head(bytes: &[u8]) -> u8 {{ bytes[0] }}\n\
             fn first(bytes: &[u8]) -> u8 {{\n    requires bytes.len() == 4;\n    views bytes[0..4];\n    ensures result == old(head(bytes));\n}} by {{\n{proof}\n}}\n"
        )
    };
    let accepted = sidecar(
        "    have head(slice::from_raw_parts(bytes.as_ptr(), bytes.len())) == head(bytes);\n    \
         have old(head(bytes)) == head(old(bytes));\n    \
         step_until(function.exit);\n    close();",
    );
    ProgramVerificationSession::new_program_prepared(&accepted, &prepared).unwrap();
    let spread = sidecar(
        "    have head(bytes, bytes.len()) == head(bytes);\n    step_until(function.exit);\n    close();",
    );
    let error = ProgramVerificationSession::new_program_prepared(&spread, &prepared)
        .err()
        .expect("two arguments for one slice must be refused")
        .to_string();
    assert!(
        error.contains("function `head` expects 1 argument(s), got 2"),
        "{error}"
    );
    let failing =
        sidecar("    have head(bytes) == 7u8;\n    step_until(function.exit);\n    close();");
    let error = ProgramVerificationSession::new_program_prepared(&failing, &prepared)
        .err()
        .expect("an unproved fact must fail")
        .to_string();
    assert!(
        !error.contains("bytes.len())"),
        "a slice prints as one argument: {error}"
    );
}

/// A slice in a value position, a pure function's result, an `Option`
/// payload or an enum field, is the built-in `Slice<T>`. Rust's methods
/// read it, `s.len()`, `s[i]` and `s.as_ptr()`, a slice parameter takes it
/// as one argument, and a failure prints it in those spellings.
#[cfg(not(feature = "fast-gate"))]
/// A method means what its receiver's type says, however the receiver was
/// introduced: a slice bound by a `match` arm or a `let` reads with Rust's
/// slice methods, resolved once its type is known
/// (`design/typed-method-resolution.md`).
#[test]
fn rust_methods_resolve_by_the_receivers_type() {
    let p = Project::new("pub fn first(bytes: &[u8]) -> u8 { bytes[0] }\n");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = |claims: &str| {
        format!(
            "import click::rust::slice;\nverifying \"borrow.rs\";\n\
             function half(bytes: &[u8]) -> &[u8] {{ slice::from_raw_parts(bytes.as_ptr(), bytes.len() / 2u64) }}\n\
             function some_half(bytes: &[u8]) -> Option<&[u8]> {{ Option::Some(half(bytes)) }}\n\
             fn first(bytes: &[u8]) -> u8 {{\n    requires bytes.len() == 4u64;\n    views bytes[0..4];\n    ensures result == bytes[0];\n}} by {{\n    \
             have half(bytes).len() == 2u64;\n    \
             have some_half(bytes) == Option::Some(half(bytes)) by {{ reveal(some_half(bytes)); close(); }}\n{claims}\n    \
             step_until(function.exit);\n    close();\n}}\n"
        )
    };
    let accepted = sidecar(
        "    have (match some_half(bytes) { Option::Some(s) => s.len(), Option::None => 0u64 }) == 2u64;\n    \
         have (let s = half(bytes); s.len()) == 2u64;\n    \
         have (let s = half(bytes); s[..1].len()) == 1u64;",
    );
    ProgramVerificationSession::new_program_prepared(&accepted, &prepared).unwrap();
    for (claim, printed) in [
        (
            "have (match some_half(bytes) { Option::Some(s) => s.size(), Option::None => 0u64 }) == 2u64;",
            "`Slice<uint8>` has no method `size`",
        ),
        (
            "have (match some_half(bytes) { Option::Some(s) => s[1..].len(), Option::None => 0u64 }) == 1u64;",
            "implies 1u64 <= s.len()",
        ),
        (
            "have (match some_half(bytes) { Option::Some(s) => s[1], Option::None => 0u8 }) == 7u8;",
            "Some(s) => old(s[1])",
        ),
    ] {
        let error = ProgramVerificationSession::new_program_prepared(&sidecar(claim), &prepared)
            .err()
            .unwrap_or_else(|| panic!("`{claim}` must fail"))
            .to_string();
        assert!(
            error.contains(printed),
            "`{claim}` prints `{printed}`: {error}"
        );
    }
}

/// A `&str` in a value position is the string slice `Str`
/// (`design/rust-slice-values.md`, "String slices"): `str`'s methods read
/// it, `s.as_bytes()` is the same bytes as a byte slice, and a failure
/// prints a string slice and its bytes with those methods.
#[cfg(not(feature = "fast-gate"))]
#[test]
fn rust_slice_string_values_read_with_str_methods() {
    let p = Project::new("pub fn first(bytes: &[u8]) -> u8 { bytes[0] }\n");
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = |claims: &str| {
        format!(
            "verifying \"borrow.rs\";\n\
             function text(bytes: &[u8]) -> &str {{ click::rust::str::from_utf8_unchecked(bytes) }}\n\
             function width(s: &str) -> usize {{ s.as_bytes().len() }}\n\
             fn first(bytes: &[u8]) -> u8 {{\n    requires bytes.len() == 4u64;\n    views bytes[0..4];\n    ensures result == bytes[0];\n}} by {{\n{claims}\n    \
             step_until(function.exit);\n    close();\n}}\n"
        )
    };
    let accepted = sidecar(
        "    have text(bytes).as_bytes() == bytes[0..4] by { reveal(text(bytes)); close(); }\n    \
         have text(bytes).len() == 4u64 by { reveal(text(bytes)); close(); }\n    \
         have text(bytes).as_ptr() == bytes.as_ptr() by { reveal(text(bytes)); close(); }\n    \
         have width(text(bytes)) == text(bytes).len() by { reveal(width(text(bytes))); close(); }",
    );
    ProgramVerificationSession::new_program_prepared(&accepted, &prepared).unwrap();
    for (claim, printed) in [
        ("have text(bytes).len() == 3u64;", "text(bytes).len()"),
        ("have text(bytes)[0] == 0u8;", "`Str` has no method `[]`"),
        (
            "have text(bytes) == bytes[0..4];",
            "cannot compare `Str` and `Slice<uint8>`",
        ),
    ] {
        let error = ProgramVerificationSession::new_program_prepared(&sidecar(claim), &prepared)
            .err()
            .unwrap_or_else(|| panic!("`{claim}` must fail"))
            .to_string();
        assert!(
            error.contains(printed),
            "`{claim}` prints `{printed}`: {error}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.7s in the parallel gate"]
fn rust_slice_local_lengths_follow_a_recorded_point() {
    let p = Project::new(
        r#"
pub fn retarget(bytes: &[u8], left_len: usize) -> usize {
    let (mut left, right) = bytes.split_at(1);
    let first = left.len();
    left = right;
    first + left.len() + left_len
}
pub fn scalar(words: &[u32], view_len: usize) -> usize {
    let view = words;
    view.len() ^ view_len
}
"#,
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = r#"verifying "borrow.rs";
fn retarget(bytes: &[u8], left_len: usize) -> usize {
    requires bytes.len() == 4u64;
    requires left_len == 7u64;
    ensures result == 11u64;
} by {
    step_until(statement(1).entry);
    have left.len() == 1u64;
    step_until(statement(3).entry);
    have left.len() == 3u64;
    have at(statement(1).entry, left.len()) == 1u64;
    have left_len == 7u64;
    step_until(function.exit);
    close();
}
fn scalar(words: &[u32], view_len: usize) -> usize {
    requires words.len() == 4u64;
    requires view_len == 2u64;
    ensures result == 6u64;
}
"#;
    let verify = |source: &str| {
        ProgramVerificationSession::new_program_prepared(source, &prepared)
            .map(|_| ())
            .map_err(|error| error.report())
    };
    verify(sidecar).unwrap();
    assert!(
        verify(&sidecar.replace(
            "at(statement(1).entry, left.len()) == 1u64",
            "at(statement(1).entry, left.len()) == 3u64",
        ))
        .is_err()
    );
    let claim = &claims::claim_prepared(sidecar, &prepared, "ensures result == 11u64;\n} ‸by {");
    let expanded =
        click::surface::expand_program_prepared_claim_source_by_label(sidecar, &prepared, claim)
            .unwrap_or_else(|error| panic!("{}", error.report()));
    assert!(
        expanded.contains("at(statement(1).entry, left.len())"),
        "{expanded}"
    );
    click::surface::without_implicit_solve_for_claim(claim, || verify(&expanded)).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3.7s in the parallel gate"]
fn rust_slice_parameter_length_and_source_parameter_are_distinct() {
    let p = Project::new(
        "pub fn byte_count(bytes: &[u8], bytes_len: usize) -> usize { bytes.len() + bytes_len }
         pub fn word_count(words: &[u32], words_len: usize) -> usize { words.len() + words_len }",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = r#"
        verifying "borrow.rs";
        fn byte_count(bytes: &[u8], bytes_len: usize) -> usize {
            requires bytes.len() == 2u64;
            requires bytes_len == 3u64;
            ensures result == old(bytes.len()) + bytes_len;
        } by {
            have bytes.len() < bytes_len;
            step_until(function.exit);
            close();
        }
        fn word_count(words: &[u32], words_len: usize) -> usize {
            requires words.len() == 4u64;
            requires words_len == 5u64;
            ensures result == words.len() + words_len;
        }
    "#;
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared).unwrap();
    let claim = &claims::claim_prepared(
        sidecar,
        &prepared,
        "ensures result == old(bytes.len()) + bytes_len;\n        } ‸by {",
    );
    let expanded =
        click::surface::expand_program_prepared_claim_source_by_label(sidecar, &prepared, claim)
            .unwrap();
    assert!(expanded.contains("bytes.len() < bytes_len"), "{expanded}");
    click::surface::without_implicit_solve_for_claim(claim, || {
        ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
            .map(|_| ())
            .map_err(|error| error.report())
    })
    .unwrap();
}

fn rust_slice_values_import() -> click::languages::rust::PreparedRustImport {
    let source = "pub fn first(bytes: &[u8]) -> u8 { bytes[0] }\n";
    gate_fixtures::project("slice-values", source)
        .prepared()
        .unwrap()
}

fn rust_slice_values_sidecar(claims: &str) -> String {
    format!(
        "import click::rust::slice;\nverifying \"borrow.rs\";\n\
         function half(bytes: &[u8]) -> &[u8] {{ slice::from_raw_parts(bytes.as_ptr(), bytes.len() / 2u64) }}\n\
         function some_half(bytes: &[u8]) -> Option<&[u8]> {{ Option::Some(half(bytes)) }}\n\
         function size(bytes: &[u8]) -> usize {{ bytes.len() }}\n\
         spec enum Window {{ Window(&[u8], usize), }}\n\
         fn first(bytes: &[u8]) -> u8 {{\n    requires bytes.len() == 4u64;\n    views bytes[0..4];\n    ensures result == bytes[0];\n}} by {{\n{claims}\n    step_until(function.exit);\n    close();\n}}\n"
    )
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 6.2s in the parallel gate"]
fn rust_slice_values_read_with_rust_methods() {
    let prepared = rust_slice_values_import();
    let accepted = rust_slice_values_sidecar(
        "    have half(bytes).len() == bytes.len() / 2u64;\n    \
         have half(bytes)[0] == bytes[0];\n    \
         have half(bytes).as_ptr() == bytes.as_ptr();\n    \
         have size(half(bytes)) == bytes.len() / 2u64;\n    \
         have some_half(bytes) == Option::Some(half(bytes));\n    \
         have half(bytes).len() - 1u64 == 1u64;\n    \
         have bytes[1..3].len() == 2u64;\n    \
         have bytes[1..3][0] == bytes[1];\n    \
         have bytes[2..].len() == 2u64;\n    \
         have bytes[..2][1] == bytes[1];\n    \
         have half(bytes).len() == 2u64;\n    \
         have half(bytes)[1..].len() == 1u64;\n    \
         have forall (k: uint64) { k <= 2u64 implies bytes[k..2] == bytes[k..2] };\n    \
         have forall (k: uint64) { k <= 4u64 implies bytes[k..].len() == bytes.len() - k };\n    \
         have size(bytes[1..]) == 3u64;\n    \
         have bytes[0..4] == slice::from_raw_parts(bytes.as_ptr(), 4u64);",
    );
    ProgramVerificationSession::new_program_prepared(&accepted, &prepared).unwrap();
    // The subslice bound follows from the function definition and the entry
    // length once `half(bytes)` is revealed, without a preceding
    // `have half(bytes).len() == 2u64`.
    ProgramVerificationSession::new_program_prepared(
        &rust_slice_values_sidecar(
            "    reveal(half(bytes));\n    have half(bytes)[1..].len() == 1u64;",
        ),
        &prepared,
    )
    .unwrap();
    // Each refused claim, and the goal it leaves, print in spellings that
    // read back as the same terms: a slice built as a subslice is that
    // subslice, and one built any other way is its construction,
    // `slice::from_raw_parts(p, n)`.
    rust_slice_value_refusals(
        &prepared,
        &[
            (
                "have half(bytes)[1] == 7u8;",
                &["`half(bytes)[1] == 7u8`", "goal: old(half(bytes)[1]) == 7"],
            ),
            (
                "have bytes[0..5].len() == 5u64;",
                &["not established", "`5u64 <= bytes.len()`"],
            ),
            (
                "have bytes[3..1].len() == 0u64;",
                &["the subslice `[3..1]` starts past its end"],
            ),
            (
                "have forall (k: uint64) { bytes[k..2] == bytes[k..2] };",
                &["not established", "<= 2u64"],
            ),
        ],
    );
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: additional slice value diagnostic and bounds permutations"]
fn rust_slice_values_refuse_additional_claims() {
    rust_slice_value_refusals(
        &rust_slice_values_import(),
        &[
            (
                "have half(bytes).len() == 3u64;",
                &["`half(bytes).len() == 3u64`"][..],
            ),
            (
                "have half(bytes).as_ptr() == bytes.as_ptr() + 1;",
                &["goal: half(bytes).as_ptr() == &bytes[1]"],
            ),
            (
                "have bytes[1..3][1] == 7u8;",
                &["`bytes[1..3][1] == 7u8`", "goal: old(bytes[2]) == 7"],
            ),
            (
                "have bytes[1..][0] == 7u8;",
                &["`bytes[1..][0] == 7u8`", "goal: old(bytes[1]) == 7"],
            ),
            (
                "have bytes[..2][0] == 7u8;",
                &["`bytes[..2][0] == 7u8`", "goal: old(bytes[0]) == 7"],
            ),
            (
                "have bytes[1..3].len() == 3u64;",
                &["`bytes[1..3].len() == 3u64`"],
            ),
            (
                "have slice::from_raw_parts(&bytes[1], 2u64) == bytes[1..2];",
                &["goal: click::rust::slice::from_raw_parts(&bytes[1], 2u64) == bytes[1..2]"],
            ),
            (
                "have bytes[1..3] == bytes[1..2];",
                &["goal: bytes[1..3] == bytes[1..2]"],
            ),
            (
                "have half(bytes)[3..].len() == 0u64;",
                &["not established", "`3u64 <= half(bytes).len()`"],
            ),
        ],
    );
}

fn rust_slice_value_refusals(
    prepared: &click::languages::rust::PreparedRustImport,
    cases: &[(&str, &[&str])],
) {
    for &(claim, printed) in cases {
        let error = ProgramVerificationSession::new_program_prepared(
            &rust_slice_values_sidecar(claim),
            prepared,
        )
        .err()
        .unwrap_or_else(|| panic!("`{claim}` must fail"))
        .to_string();
        for &printed in printed {
            assert!(
                error.contains(printed),
                "`{claim}` prints `{printed}`: {error}"
            );
        }
        assert!(
            !error.contains("__slice_"),
            "no internal binder is printed: {error}"
        );
    }
}

/// A reference to a struct with a slice or string field is a parameter like
/// any other: its contract covers the fields beside the slice. Storing the
/// slice itself is refused when the program is captured.
#[test]
fn a_struct_with_a_slice_field_verifies_beside_the_slice() {
    let source = "pub struct Head<'a> { pub rest: &'a [u32], pub name: &'a str, pub count: u32 }
pub fn count(head: &Head) -> u32 { head.count }
pub fn reset(head: &mut Head) { head.count = 4; }
";
    let p = Project::new(source);
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let sidecar = |count: &str, reset: &str| {
        format!(
            "verifying \"borrow.rs\";
fn count(head: &Head) -> u32 {{ ensures {count}; }}
fn reset(head: &mut Head) {{ ensures {reset}; }}
"
        )
    };
    let verify =
        |sidecar: String| ProgramVerificationSession::new_program_prepared(&sidecar, &prepared);
    verify(sidecar("result == head.count", "head.count == 4")).unwrap();
    assert!(verify(sidecar("result == 4", "head.count == 4")).is_err());
    assert!(
        verify(sidecar(
            "result == head.count",
            "head.count == old(head.count)"
        ))
        .is_err()
    );

    let p = Project::new(
        "pub struct Head<'a> { pub rest: &'a [u32] }
pub fn put<'a>(head: &mut Head<'a>, rest: &'a [u32]) { head.rest = rest; }
",
    );
    let error = p.refresh().unwrap_err();
    assert!(
        error.contains("storing a slice or string reference in memory is unsupported"),
        "{error}"
    );
}

/// A borrow stored in a boxed struct still reaches the local it was taken
/// from: each write through `d.p` changes `x`, not only the first, and `y`,
/// which is not borrowed there, keeps its value.
#[test]
fn writes_through_a_borrow_in_a_box_update_the_borrowed_local() {
    let p = Project::isolated(
        "pub struct Bx<'a> { p: &'a mut i32, v: i32 }
pub fn s7(a: &mut i32) { *a = 7; }
pub fn s5(a: &mut i32) { *a = 5; }
pub fn borrowed() -> i32 { let mut x = 2; { let mut d = Box::new(Bx { p: &mut x, v: 0 }); s7(d.p); s5(d.p); } x }
pub fn beside() -> i32 { let mut x = 2; let mut y = 1; s7(&mut y); { let mut d = Box::new(Bx { p: &mut x, v: 0 }); s7(d.p); s5(d.p); } y }
",
    );
    fs::write(
        p.project_file(),
        r#"{"units": {"m": {"language": "rust", "sources": {"borrow.rs": {}},
            "crate": {"name": "m", "edition": "2021", "features": [],
                "roots": ["m::s7", "m::s5", "m::borrowed", "m::beside"],
                "files": ["borrow.rs"]}}}}"#,
    )
    .unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let verify = |borrowed: &str, beside: &str| {
        ProgramVerificationSession::new_program_prepared(
            &format!(
                "verifying \"borrow.rs\";
fn m::s7(a: &mut i32) {{ owns *a; ensures *a == 7; }}
fn m::s5(a: &mut i32) {{ owns *a; ensures *a == 5; }}
fn m::borrowed() -> i32 {{ ensures {borrowed}; }}
fn m::beside() -> i32 {{ ensures {beside}; }}
"
            ),
            &prepared,
        )
    };
    verify("result == 5", "result == 7").unwrap();
    assert!(verify("result == 7", "result == 7").is_err());
    assert!(verify("result == 5", "result == 5").is_err());
}

// `T` has a size, so the generic contract may view it as bytes. At a box the
// operand is a pointer to a pointer, which has no byte view: the caller's
// refusal is an ordinary one, not an internal error.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: live Charon capture of a generic caller"]
fn charon_a_byte_view_refused_at_a_type_argument_is_unsupported() {
    let p = Project::new(
        "pub fn g<T>(b: Box<T>) -> Box<T> { b }\n\
         pub fn f(b: Box<Box<u32>>) -> Box<Box<u32>> { g(b) }",
    );
    fs::write(
        p.project_file(),
        r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}},
            "crate": {"name": "borrow", "edition": "2021", "features": [],
                      "roots": ["borrow::g", "borrow::f"], "files": ["borrow.rs"]}}}}"#,
    )
    .unwrap();
    let source = r#"verifying "borrow.rs";
fn borrow::g<T>(b: Box<T>) -> Box<T> {
    ensures representation((b as (uint8*)), 0u64, 4u64)
        == representation((b as (uint8*)), 0u64, 4u64);
}
fn borrow::f(b: Box<Box<u32>>) -> Box<Box<u32>> { ensures true; }
"#;
    fs::write(p.root.join("borrow.click"), source).unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    let error = ProgramVerificationSession::new_program_prepared(source, &prepared)
        .err()
        .expect("a pointer has no byte view");
    let report = error.report();
    assert_eq!(
        error.kind(),
        click::surface::ClickErrorKind::Unsupported,
        "{report}"
    );
    assert!(
        report.contains("byte-view cast expects a scalar object pointer"),
        "{report}"
    );
}

/// The iterator's size is not known, so `[0..8]` may leave it. The refusal says
/// so, though a temporary that no source name reaches is owned beside it.
#[test]
fn rust_vec_iterator_is_separate_from_its_vec_over_its_own_size() {
    let source = "pub fn any<T>(v: &Vec<T>) -> bool {\n    let mut seen = false;\n    for _item in v.iter() {\n        seen = true;\n    }\n    seen\n}\n";
    let sidecar = |end: &str| {
        format!(
            "import click::rust::vec;\nverifying \"borrow.rs\";\n\nfn borrow::any<T>(v: &Vec<T>) -> bool {{\n    ensures true;\n}} by {{\n    step_until(loop(0).entry);\n    have separate(memory((&iter as (uint8*))[0..{end}]), memory(*v));\n    loop {{\n        decreases vec::remaining(iter);\n        maintain by {{\n            step_until(statement(1).call(3).entry);\n            step();\n            match statement(1).call(3).result {{\n                Option::Some(x) => {{ step_until(loop.back_edge); }},\n                Option::None => {{ finish(); }},\n            }}\n        }}\n    }}\n    step_until(function.exit);\n}}\n"
        )
    };
    let p = Project::isolated(source);
    fs::write(
        p.project_file(),
        r#"{"units": {"borrow": {"language": "rust", "sources": {"borrow.rs": {}}, "crate": {"name": "borrow", "edition": "2021", "features": [], "roots": ["borrow::any"], "files": ["borrow.rs"]}}}}"#,
    )
    .unwrap();
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(&sidecar("sizeof(Iter<T>)"), &prepared)
        .unwrap();
    let refused = ProgramVerificationSession::new_program_prepared(&sidecar("8"), &prepared)
        .err()
        .expect("the range may leave the iterator")
        .to_string();
    assert!(refused.contains("could not establish"), "{refused}");
}
