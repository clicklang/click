//! The pinned Linux rbtree closure, shared by import and verification tests.
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    io::Read,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};

/// The unit's prepared artifact and the sidecar, relative to the project.
pub const ARTIFACT: &str = ".click/captures/linux/lib/rbtree.c.i";
pub const SIDECAR: &str = "rbtree.click";

pub fn fixture() -> PathBuf {
    crate::workspace_root().join("integrations/linux-rbtree")
}

pub fn sha256(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

pub fn manifest() -> serde_json::Value {
    serde_json::from_slice(&fs::read(fixture().join("manifest.json")).unwrap()).unwrap()
}

pub fn text<'a>(value: &'a serde_json::Value, path: &[&str]) -> &'a str {
    path.iter()
        .fold(value, |value, key| &value[*key])
        .as_str()
        .unwrap_or_else(|| panic!("manifest has no string at {path:?}"))
}

/// The closure extracted into a fresh directory, removed on drop.
pub struct Closure(pub PathBuf);

impl Drop for Closure {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Extracts the checked-in archive after checking it, member by member,
/// against the manifest.
pub fn extract_closure(manifest: &serde_json::Value) -> Closure {
    let archive = fs::read(fixture().join("input-closure.tar.gz")).unwrap();
    extract_archive(manifest, &archive, true)
}

/// `check_archive_hash` is false only for the tamper regressions, which
/// reach the per-member checks behind the whole-archive hash.
pub fn extract_archive(
    manifest: &serde_json::Value,
    archive: &[u8],
    check_archive_hash: bool,
) -> Closure {
    if check_archive_hash {
        assert_eq!(
            sha256(archive),
            text(manifest, &["closure", "archive_sha256"]),
            "input-closure.tar.gz differs from manifest.json"
        );
    }
    let mut expected = manifest["closure"]["files"]
        .as_array()
        .unwrap()
        .iter()
        .map(|file| {
            (
                file["path"].as_str().unwrap().to_string(),
                (
                    file["sha256"].as_str().unwrap().to_string(),
                    file["bytes"].as_u64().unwrap(),
                ),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let notices = manifest["closure"]["notices"]
        .as_array()
        .unwrap()
        .iter()
        .map(|notice| notice.as_str().unwrap())
        .collect::<Vec<_>>();

    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let root = std::env::temp_dir().join(format!(
        "click-linux-rbtree-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&root).expect("create isolated closure directory");
    let closure = Closure(root);
    let mut entries = tar::Archive::new(flate2::read::GzDecoder::new(archive));
    for entry in entries.entries().unwrap() {
        let mut entry = entry.unwrap();
        assert!(
            entry.header().entry_type().is_file(),
            "the closure holds only regular files"
        );
        let path = entry.path().unwrap().to_str().unwrap().to_string();
        let mut bytes = Vec::new();
        entry.read_to_end(&mut bytes).unwrap();
        match expected.remove(&path) {
            Some((digest, size)) => {
                assert_eq!(bytes.len() as u64, size, "{path}: size differs");
                assert_eq!(sha256(&bytes), digest, "{path}: content differs");
            }
            None => assert!(
                notices.contains(&path.as_str()),
                "{path}: not a recorded input"
            ),
        }
        assert!(
            Path::new(&path)
                .components()
                .all(|part| matches!(part, std::path::Component::Normal(_))),
            "{path}: not a plain relative path"
        );
        let target = closure.0.join(&path);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::write(target, bytes).unwrap();
    }
    assert!(
        expected.is_empty(),
        "recorded inputs missing from the closure: {:?}",
        expected.keys().collect::<Vec<_>>()
    );
    closure
}

/// A project laid out as the committed import expects: the checked closure
/// extracted into `inputs/`, beside the named fixture files.
pub fn import_layout(manifest: &serde_json::Value, files: &[&str]) -> Closure {
    let extracted = extract_closure(manifest);
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let root = fs::canonicalize(std::env::temp_dir())
        .unwrap()
        .join(format!(
            "click-linux-rbtree-import-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    fs::create_dir(&root).expect("create isolated import directory");
    let layout = Closure(root);
    fs::rename(&extracted.0, layout.0.join("inputs")).expect("move the closure into inputs/");
    for name in files {
        let destination = layout.0.join(name);
        fs::create_dir_all(destination.parent().unwrap()).unwrap();
        fs::copy(fixture().join(name), destination).unwrap();
    }
    layout
}
