//! The same logical span proof for both pinned standard libraries.

use std::{fs, path::Path};

use click::cli::read_click_project;
use click::languages::cpp::PreparedCppImport;
use click::surface::{
    ProgramInputs, expand_project_claim_source_by_label, verify_program_prepared_project,
    without_implicit_solve,
};

pub const CPP: &str = include_str!("../fixtures/span-by-value/span-probe.cpp");
const PROOF: &str = include_str!("../fixtures/span-by-value/span.click");

pub fn check(root: &Path, import: &PreparedCppImport) {
    let path = root.join("span.click");
    fs::write(&path, PROOF).unwrap();
    let mut project = read_click_project(&path, PROOF).unwrap();
    let inputs = ProgramInputs::program(import);
    for contract in [
        "ensures old(std_span_size(span)) != 0u64 implies not result;",
        "ensures std_span_size(source) != 0u64 implies not result;",
    ] {
        let label = &super::claims::claim_in_project(&project, &inputs, contract);
        let expanded = expand_project_claim_source_by_label(&project, &inputs, label)
            .unwrap_or_else(|error| panic!("{}", error.report()));
        for layout_access in ["__data_", "__size_", "_M_ptr", "_M_extent"] {
            assert!(!expanded.contains(layout_access), "{expanded}");
        }
        project = project.with_entry_source(expanded);
    }
    without_implicit_solve(|| verify_program_prepared_project(&project, import))
        .unwrap_or_else(|error| panic!("{}", error.report()));

    for changed in [
        PROOF.replace("0u64 implies result", "0u64 implies not result"),
        // The copy grants no access to the backing.
        PROOF.replace(
            "    views std_span_size(source);\n    ensures",
            "    views std_span_size(source);\n    ensures viewable(std_span_data(source)[0..1]);\n    ensures",
        ),
    ] {
        assert_ne!(changed, PROOF);
        let project = read_click_project(&path, &changed).unwrap();
        let error = verify_program_prepared_project(&project, import)
            .expect_err("the span copy must not establish this claim");
        assert!(error.message().contains("unclosed goal"), "{}", error.report());
    }
}
