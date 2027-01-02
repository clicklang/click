use super::*;

fn opened<'a>(
    method: &'a Function,
    spec: &'a LoanResult<returned_loans::Origin<'_>>,
    order: usize,
    parent: Option<usize>,
) -> Loan<'a> {
    let mut steps = 1..;
    let mut loan = Loan::bind(order, 0, method, spec, || steps.next().unwrap()).unwrap();
    loan.parents.extend(parent);
    loan
}

/// A chain in nonnumeric block order. One arm uses the innermost loan,
/// the other only the root. Each dependent must end before its inputs.
#[test]
fn nested_loans_mark_only_new_ancestors_and_expire_inside_out() {
    use crate::languages::rust::{schema::MirBlock, test_support::mir_function};
    let block = |terminator| MirBlock {
        statements: vec![],
        terminator_site: None,
        terminator,
    };
    for n in [8usize, 64, 512] {
        let method = tests::split_method();
        let spec = LoanResult::Whole(returned_loans::Origin::library(&method).unwrap());
        let mut plan = Loans::default();
        let mut uses = vec![Vec::new(); n + 3];
        let mut blocks = vec![block(T::Return); n + 3];
        let chain = std::iter::once(0).chain((1..n).rev()).collect::<Vec<_>>();
        for (i, &id) in chain.iter().enumerate() {
            let parent = i.checked_sub(1).map(|j| chain[j]);
            uses[id].extend(parent.map(|p| (p, 1)));
            uses[id].push((id, 1));
            blocks[id] = block(T::Goto {
                target: chain.get(i + 1).copied().unwrap_or(n),
            });
            plan.opened
                .insert(id, opened(&method, &spec, n - i, parent));
        }
        blocks[n] = block(T::If {
            condition: E::Boolean { value: true },
            then_target: n + 1,
            else_target: n + 2,
        });
        uses[n + 1].push((*chain.last().unwrap(), 1));
        uses[n + 2].push((0, 1));
        let f = mir_function("loans", vec![], vec![], blocks);
        let mir = f.mir.as_ref().unwrap();
        let flow = flow::Flow::analyze(&f, mir).unwrap();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            plan.place_endings(mir, &flow, &uses).unwrap()
        });
        let at = |block| {
            &plan.ending[&MirPoint {
                block,
                statement: 1,
            }]
        };
        let order = chain.into_iter().rev().collect::<Vec<_>>();
        assert_eq!(at(n + 1), &order);
        assert_eq!(at(n + 2), &[0]);
        assert_eq!(&plan.edges[&(n, n + 2)], &order[..n - 1]);
        assert_eq!(plan.ending.len(), 2);
        assert!(work >= n && work < n * 8, "n={n}, work={work}");
    }
}

/// Several disjoint loans share a single backing. Closing all of them
/// at one call must visit the backing once and return it last.
#[test]
fn sibling_loans_expire_before_their_shared_parent() {
    use crate::languages::rust::{schema::MirBlock, test_support::mir_function};
    for n in [8usize, 64, 512] {
        let method = tests::split_method();
        let spec = LoanResult::Whole(returned_loans::Origin::library(&method).unwrap());
        let mut plan = Loans::default();
        let mut blocks = Vec::new();
        let mut uses = vec![Vec::new(); n + 2];
        for id in 0..=n {
            blocks.push(MirBlock {
                statements: vec![],
                terminator_site: None,
                terminator: T::Goto { target: id + 1 },
            });
            plan.opened
                .insert(id, opened(&method, &spec, n - id, (id != 0).then_some(0)));
            if id != 0 {
                uses[n + 1].push((id, 1));
            }
        }
        blocks.push(MirBlock {
            statements: vec![],
            terminator_site: None,
            terminator: T::Return,
        });
        let f = mir_function("siblings", vec![], vec![], blocks);
        let mir = f.mir.as_ref().unwrap();
        let flow = flow::Flow::analyze(&f, mir).unwrap();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            plan.place_endings(mir, &flow, &uses).unwrap()
        });
        assert_eq!(plan.ending.len(), 1);
        assert_eq!(
            plan.ending[&MirPoint {
                block: n + 1,
                statement: 1
            }],
            (0..=n).rev().collect::<Vec<_>>()
        );
        assert!(work >= n && work < n * 8, "n={n}, work={work}");
    }
}

/// Both a scalar and an observation can appear many times in a composed
/// index. Bind each occurrence but capture each value only once.
#[test]
fn expiry_binding_visits_the_composed_inputs_once() {
    let method = tests::vector_method(
        "Vec::index_mut",
        Type::Reference {
            mutable: true,
            pointee: Box::new(Type::U32),
        },
    );
    let split = tests::split_method();
    for leaves in [4_usize, 32, 256] {
        let mut sum = LoanInput::binary(
            LoanOperator::Add,
            LoanInput::Parameter(1),
            LoanInput::Observed {
                receiver: 0,
                observer: LoanObserver::named("Vec::len").unwrap(),
            },
        )
        .unwrap();
        for _ in 0..leaves.ilog2() {
            sum = LoanInput::binary(LoanOperator::Add, sum.clone(), sum).unwrap();
        }
        let mut origin = returned_loans::Origin::library(&method).unwrap();
        origin.loan.arguments[0] = sum.clone();
        let result = LoanResult::Whole(origin);
        let mut allocated = 0;
        let (bound, work) = crate::instrumentation::measure_deterministic_work(|| {
            Loan::bind(0, 0, &method, &result, || {
                allocated += 1;
                allocated
            })
            .unwrap()
        });
        assert_eq!(allocated, 4, "receiver, scalar, observation, snapshot");
        assert_eq!(bound.observations.len(), 1);
        assert_eq!(bound.snapshots.len(), 1);
        let mut origin = returned_loans::Origin::library(&split).unwrap();
        origin.loan.arguments[0] = sum;
        let result = LoanResult::Whole(origin);
        let (ordinary, unused) =
            crate::instrumentation::measure_deterministic_work(|| opened(&split, &result, 0, None));
        assert_eq!(ordinary.captures[1], None);
        assert!(ordinary.observations.is_empty());
        assert!(unused < 4, "an unused midpoint cost {unused}");
        assert!(
            work >= 2 * leaves && work <= 4 * leaves,
            "leaves={leaves}, work={work}"
        );
    }
}
