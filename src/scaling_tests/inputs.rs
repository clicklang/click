use super::*;

/// Loads a chain of `size` modules, each importing the next and the last,
/// and returns the work of checking their C targets. Reads each text once.
fn target_check_work(size: usize) -> usize {
    let module = |index: usize| format!("m{index}.click");
    let last = size - 1;
    let modules = (0..size).map(|index| {
        let (source, imports) = if index == last {
            (
                "target \"x86_64-unknown-linux-gnu\";\nmode \"kernel\";\n",
                vec![],
            )
        } else {
            (
                "verifying \"a.c\";\n",
                vec![module(index + 1), module(last)],
            )
        };
        ClickModuleSource::new(module(index), source, imports)
    });
    let project = ClickProject::new("m0.click", modules.collect::<Vec<_>>());
    let bytes = (project.modules().iter())
        .map(|module| module.source().len())
        .sum::<usize>();
    let read = crate::surface::ProofSourceIndex::tokenization_work();
    let root = tempfile::tempdir().unwrap();
    let (checked, work) = crate::instrumentation::measure_deterministic_work(|| {
        check_imported_targets(root.path(), &project)
    });
    checked.unwrap();
    read_imported_c_sources(root.path(), &project, &BTreeMap::new());
    assert_eq!(
        crate::surface::ProofSourceIndex::tokenization_work() - read,
        bytes
    );
    work
}

#[test]
fn imported_targets_are_checked_once_per_module() {
    let base = target_check_work(16);
    assert!(base > 0);
    for size in [64, 256, 1024] {
        let work = target_check_work(size);
        assert!(
            work * 16 <= base * size * 11 / 10,
            "{size} modules took {work} steps; 16 took {base}"
        );
    }
}
