// Scaling tests of src/surface/validation/declaration_expansion.rs.
use super::*;

#[test]
fn loading_library_modules_copies_no_theorems_for_later_parsing() {
    use crate::surface::CLICK_PROPOSITION_NODES_COPIED as copied;

    for count in [1, 8, 64] {
        let source = (0..count)
            .map(|i| {
                format!("theorem same_{i}(x: Integer) {{ ensures x == x by {{ close(); }} }}\n")
            })
            .collect::<String>();
        let before = copied.get();
        let parsed = parser::parse_library_file_items(&source).unwrap();
        assert_eq!(parsed.theorem_definitions().len(), count);
        let parsing = copied.get() - before;

        let before = copied.get();
        let loaded = load_library_modules(&[
            ("library/test.click", &source),
            ("library/next.click", "spec enum Choice { One, Two, }"),
        ])
        .unwrap();
        assert_eq!(copied.get() - before, parsing, "{count} theorems");
        assert_eq!(loaded[0].file.theorem_definitions().len(), count);
    }
}
