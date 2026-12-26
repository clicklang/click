// Deterministic scaling tests for surface/parser/transfers.rs.
use super::*;

#[test]
fn projecting_a_named_child_ignores_other_families_and_slots() {
    let work = [1, 16, 256].map(|size| {
        let mut source =
            String::from("resource cell(p: int32*) { field v: int32; owns *p; fact *p == v; }\n");
        for i in 0..size {
            source.push_str(&format!(
                "resource other{i}(p: int32*) {{ owns one: cell(p); }}\n"
            ));
        }
        let parameters = (0..size)
            .map(|i| format!("p{i}: int32*"))
            .collect::<Vec<_>>();
        source.push_str(&format!("resource group({}) {{\n", parameters.join(", ")));
        for i in 0..size {
            source.push_str(&format!("owns slot{i}: cell(p{i});\n"));
        }
        source.push('}');
        let mut parser = Parser::new(&source).unwrap();
        parser.parse_file_items(&[]).unwrap();
        let actuals = (0..size).map(|i| format!("x{i}")).collect::<Vec<_>>();
        let mut input = Parser::new(&format!("group({})", actuals.join(", "))).unwrap();
        let parent = input.parse_declared_resource_call().unwrap();
        let (selected, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(parser.associated_type(&parent, "absent").is_none());
            parser.associated_type(&parent, "slot0").unwrap()
        });
        let ResourceClause::Declared {
            name, arguments, ..
        } = selected
        else {
            panic!()
        };
        assert_eq!(name, "cell");
        assert_eq!(arguments.len(), 1);
        work
    });
    assert!(
        work[0] > 0 && work.iter().all(|w| *w == work[0]),
        "{work:?}"
    );
}
