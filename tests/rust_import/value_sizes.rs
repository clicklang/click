use super::*;

const VALUES: &str = include_str!("../../design/charon-trial/value-sizes/sizes.click");
const ENUMS: &str = include_str!("../../design/charon-trial/enum-sizes/sizes.click");

/// The claim and proof that `other` is not a byte inside `*narrow`.
const STORE_APART: &str = "ensures other != (narrow as (uint8 *)) + 1;
} by {
    have separate(memory(other[0..1]), memory(((narrow as (uint8 *)) + 1)[0..1])) by { close(); }
    apply(apart(other, (narrow as (uint8 *)) + 1));";

/// The claim and proof that `next` is not a byte inside `*level`.
const ONE_APART: &str = "ensures next != (level as (uint8 *)) + 0;
} by {
    have separate(memory(next[0..1]), memory(((level as (uint8 *)) + 0)[0..1])) by { close(); }
    apply(apart(next, (level as (uint8 *)) + 0));";

fn check(fixture: &str, sidecar: &str, false_claims: &[(&str, &str)]) {
    let p = Project::from_fixture(fixture);
    fs::write(p.root.join("borrow.click"), sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after) in false_claims {
        assert!(sidecar.contains(before), "{before}");
        let invalid = sidecar.replacen(before, after, 1);
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .unwrap_or_else(|| panic!("a false claim must fail: {after}"));
        // It is the changed claim that fails, not the sidecar's reading.
        let rendered = format!("{error:?} {error}");
        assert!(
            ["could not establish", "unclosed", "missing resource fact"]
                .iter()
                .any(|reason| rendered.contains(reason)),
            "{rendered}"
        );
    }
}

/// A library value's cell is as wide as rustc makes the value. Taking every
/// one for eight bytes proved that storing an `Option<u64>` keeps its second
/// word, and that a byte the program may hold elsewhere lies inside an
/// `Option<u8>`.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: whole-program proofs with rejected mutations"]
fn charon_library_values_take_their_compiler_size() {
    check(
        "design/charon-trial/value-sizes",
        VALUES,
        &[
            (
                "ensures (held as (uint64 *))[2] == old((held as (uint64 *))[2]);",
                "ensures (held as (uint64 *))[1] == old((held as (uint64 *))[1]);",
            ),
            (
                "ensures (held as (uint64 *))[2] == old((held as (uint64 *))[2]);",
                "ensures (&held.count)[-1] == old((&held.count)[-1]);",
            ),
            (
                "ensures held.value == value;",
                "ensures held.value == old(held.value);",
            ),
            (
                "ensures (buffer as (uint64 *))[3] == old((buffer as (uint64 *))[3]);",
                "ensures (buffer as (uint64 *))[2] == old((buffer as (uint64 *))[2]);",
            ),
            (
                "ensures slot.count == old(slot.count);",
                "ensures (slot as (uint64 *))[1] == old((slot as (uint64 *))[1]);",
            ),
            // Owning the vector at byte 8 is not owning the word before it.
            ("    owns tail.count;", "    owns tail.bytes;"),
            // `other` may be the byte after a two-byte `Option<u8>`.
            (STORE_APART, &STORE_APART.replace(" + 1", " + 2")),
        ],
    );
}

/// A crate enum's size follows its own declaration.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: whole-program proofs with rejected mutations"]
fn charon_crate_enums_take_their_compiler_size() {
    check(
        "design/charon-trial/enum-sizes",
        ENUMS,
        &[
            (
                "ensures (held as (uint64 *))[2] == old((held as (uint64 *))[2]);",
                "ensures (held as (uint64 *))[1] == old((held as (uint64 *))[1]);",
            ),
            // `next` may be the byte after a one-byte `Level`.
            (ONE_APART, &ONE_APART.replace(" + 0", " + 1")),
            // Word 5 is inside the 72 bytes of `value`, wherever they start.
            (
                "ensures around.count == old(around.count);",
                "ensures (around as (uint64 *))[5] == old((around as (uint64 *))[5]);",
            ),
        ],
    );
}

/// `#[repr(u32)]` makes `K` eight bytes, with its payload at byte 4, and
/// leaves its declaration the same. A contract proved for the two-byte `K`
/// says that a store of one keeps byte 4.
#[test]
fn a_rust_contract_is_not_imported_for_an_enum_of_another_size() {
    let source = "pub enum K { A(u8), B }
pub fn put(p: &mut TYPE, q: TYPE) { *p = q; }
pub fn via(p: &mut TYPE, q: TYPE) { put(p, q); }
";
    let keeps = |byte: u32| {
        format!("owns *p; ensures (p as (uint8 *))[{byte}] == old((p as (uint8 *))[{byte}]);")
    };
    // The largest leaves a size the kernel keeps symbolic.
    for (ty, byte, attribute, same) in [
        ("K", 4, "", true),
        ("K", 4, "#[repr(u32)] ", false),
        ("K", 4, "#[repr(align(8192))] ", false),
        ("Option<K>", 8, "", true),
        ("Option<K>", 8, "#[repr(u32)] ", false),
        ("Option<Option<K>>", 8, "#[repr(u32)] ", false),
    ] {
        let source = source.replace("TYPE", ty);
        let p = Project::isolated(&format!("{attribute}{source}"));
        fs::write(p.root.join("one.rs"), &source).unwrap();
        fs::write(
            p.project_file(),
            r#"{"units": {
                "one": {"language": "rust", "sources": {"one.rs": {}}},
                "borrow": {"language": "rust", "sources": {"borrow.rs": {}}}}}"#,
        )
        .unwrap();
        p.refresh().unwrap();
        let claim = keeps(byte);
        fs::write(
            p.root.join("one.click"),
            format!("verifying \"one.rs\";\nfn put(p: &mut {ty}, q: {ty}) {{ {claim} }}\n"),
        )
        .unwrap();
        fs::write(
            p.root.join("borrow.click"),
            format!(
                "import \"one.click\";\nverifying \"borrow.rs\";\nfn via(p: &mut {ty}, q: {ty}) {{ {claim} }}\n"
            ),
        )
        .unwrap();
        let output = p.cli(&["verify"]);
        let error = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), same, "{ty} {attribute}: {error}");
        if !same {
            let differs = "the two sidecars' sources declare `K` differently";
            assert!(error.contains(differs), "{ty} {attribute}: {error}");
        }
    }
}
