use super::*;
use crate::surface::{ClickModuleSource, ClickProject, verify_c_project};

/// Verifies one function of a file whose `size` others, a chain of calls,
/// each have an imported contract, and returns the work.
fn work(size: usize) -> usize {
    let mut chain = "static int k0(void) { return 1; }\n".to_owned();
    let mut library = "verifying \"a.c\";\nint32 k0() { ensures result == 1; }\n".to_owned();
    for i in 1..size {
        chain += &format!("static int k{i}(void) {{ return k{}(); }}\n", i - 1);
        library += &format!("int32 k{i}() {{ ensures result == 1; }}\n");
    }
    let last = size - 1;
    let entry = "import \"a.click\";\nverifying \"b.c\";\nint32 go() { ensures result == 1; }\n";
    let project = ClickProject::new(
        "b.click",
        [
            ClickModuleSource::new("a.click", library, []),
            ClickModuleSource::new("b.click", entry, ["a.click".to_string()]),
        ],
    )
    .with_imported_c_sources([("a.c".to_string(), chain.clone())]);
    let b = format!("{chain}int go(void) {{ return k{last}(); }}\n");
    COMPARISON_WORK.set(0);
    verify_c_project(&project, &[("b.c", &b)]).unwrap_or_else(|error| panic!("{}", error.report()));
    COMPARISON_WORK.get()
}

#[test]
fn imported_contracts_compare_each_function_once() {
    let base = work(16);
    assert!(base > 0);
    for size in [32, 64, 128] {
        let work = work(size);
        assert!(
            work * 16 <= base * size * 11 / 10,
            "{size} imported contracts took {work} steps; 16 took {base}"
        );
    }
}
