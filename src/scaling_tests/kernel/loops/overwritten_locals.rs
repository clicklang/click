use super::*;
use crate::kernel::program_expression::variable;

/// One pointer local per unit, assigned under both arms of its own `if` and
/// freed under one: each walk costs what each `if` changes, not what came
/// before it.
#[test]
fn finding_overwritten_locals_is_linear_in_the_body() {
    let mut costs = Vec::new();
    for size in [16usize, 64, 256] {
        let assign = |name: &str| crate::kernel::program_assign(name, variable("p"));
        let mut names = BTreeSet::new();
        let mut items = Vec::new();
        for index in 0..size {
            let name = format!("z{index}");
            names.insert(BindingName::from(name.as_str()));
            items.push(crate::kernel::program_if(
                variable("c"),
                assign(&name),
                assign(&name),
            ));
            items.push(crate::kernel::program_if(
                variable("c"),
                ProgramStatement::HeapFree {
                    pointer: variable(&name),
                },
                ProgramStatement::Skip,
            ));
        }
        let body = items
            .into_iter()
            .reduce(|left, right| {
                ProgramStatement::seq(std::sync::Arc::new(left), std::sync::Arc::new(right))
            })
            .unwrap();
        let mut read = BTreeSet::new();
        let mut assigned = Some(Default::default());
        let mut open = PersistentMap::default();
        for name in &names {
            open.insert(name.clone(), ());
        }
        let mut freed = BTreeSet::new();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            reads_before_assignment(&body, &names, &mut assigned, &mut read);
            frees_last(&body, &mut Some(open), &mut freed);
        });
        assert!(read.is_empty());
        assert_eq!(freed, names);
        assert_eq!(assigned.unwrap().len(), size);
        costs.push((size, work));
    }
    assert!(
        costs.windows(2).all(|pair| pair[1].1 <= 6 * pair[0].1),
        "the walk grows faster than the body: {costs:?}"
    );
}
