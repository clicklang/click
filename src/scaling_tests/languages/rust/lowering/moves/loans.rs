use super::*;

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
            plan.opened.insert(
                id,
                Loan {
                    second: None,
                    order: n - i,
                    parents: parent.into_iter().collect(),
                    captures: vec![],
                    slot: i as u32,
                    expiry_uses_slot: true,
                    alternative: None,
                    expiry: Expiry {
                        function: "release".into(),
                        inputs: vec![],
                        before: None,
                    },
                },
            );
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
        let mut plan = Loans::default();
        let mut blocks = Vec::new();
        let mut uses = vec![Vec::new(); n + 2];
        for id in 0..=n {
            blocks.push(MirBlock {
                statements: vec![],
                terminator_site: None,
                terminator: T::Goto { target: id + 1 },
            });
            plan.opened.insert(
                id,
                Loan {
                    second: None,
                    order: n - id,
                    parents: (id != 0).then_some(0).into_iter().collect(),
                    captures: vec![],
                    slot: id as u32,
                    expiry_uses_slot: true,
                    alternative: None,
                    expiry: Expiry {
                        function: "release".into(),
                        inputs: vec![],
                        before: None,
                    },
                },
            );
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
