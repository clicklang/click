fn entry_tree(start: usize, end: usize) -> LoopEntryBranches {
    if end - start == 1 {
        return LoopEntryBranches::Leaf(vec![start]);
    }
    let middle = (start + end) / 2;
    LoopEntryBranches::Split {
        condition: SyntaxProposition::PredicateCall {
            name: format!("guard_{start}_{end}"),
            arguments: vec![],
        },
        yes: Box::new(entry_tree(start, middle)),
        no: Box::new(entry_tree(middle, end)),
    }
}

#[test]
fn loop_entry_capture_work_tracks_emitted_branches() {
    for size in [2, 4, 8, 16, 32] {
        let tree = entry_tree(0, size);
        let paths = (0..size)
            .map(|i| {
                Some(Ok(vec![ProofTactic::PointLet {
                    name: format!("path_{i}"),
                    point: crate::surface::ProgramPointRef {
                        region: crate::surface::CodeRegionRef::Region(0),
                        kind: crate::surface::ProgramPointKind::Entry,
                    },
                }]))
            })
            .collect::<Vec<_>>();
        let (expanded, work) = crate::instrumentation::measure_deterministic_work(|| {
            guarded_entry_expansion(&tree, &paths).unwrap().unwrap()
        });
        assert_eq!(work, 3 * size - 1);
        let mut pending = vec![expanded.as_slice()];
        let mut leaves = 0;
        while let Some(tactics) = pending.pop() {
            match tactics {
                [ProofTactic::If(branch)] => {
                    pending.push(&branch.then_tactics);
                    pending.push(&branch.else_tactics);
                }
                [ProofTactic::PointLet { .. }] => leaves += 1,
                _ => panic!("unexpected entry certificate"),
            }
        }
        assert_eq!(leaves, size);
    }
}

#[test]
fn initialize_selection_walks_the_script_once_and_copies_only_selected_paths() {
    let site = ProofSite::FunctionClaim {
        function_name: "spin".into(),
        claim: ContractProofClaim::Grouped,
    };
    for depth in [8, 32, 128] {
        let mut body = vec![ProofTactic::Close];
        for _ in 0..depth {
            body = vec![ProofTactic::If(ProofIf {
                condition: SyntaxProposition::PredicateCall {
                    name: "guard".into(),
                    arguments: vec![],
                },
                ensuring: None,
                then_tactics: body,
                else_tactics: vec![ProofTactic::Close],
            })];
        }
        body.push(ProofTactic::Close);
        // The innermost then arm, the outermost else and the shared tail.
        let first = 7;
        let last = first + 2 * depth + 1;
        let selected = [first + depth, last - 1, last].map(|index| (index, vec![]));
        let capture = ExpansionCapture::for_tactics(site.clone(), &selected);
        let (recorders, work) = crate::instrumentation::measure_deterministic_work(|| {
            capture.proposition_script(&site, first, &body).unwrap()
        });
        let mut deep = vec![first];
        deep.resize(1 + 2 * depth, 0);
        let paths = [deep, vec![first, 1, 0], vec![last]];
        assert_eq!(recorders.targets.len(), paths.len());
        for ((_, recorder), path) in recorders.targets.iter().zip(&paths) {
            assert!(Arc::ptr_eq(
                recorder,
                &recorders.nested.at_path(path).unwrap()
            ));
        }
        assert_eq!(
            work,
            2 * depth + 2 + paths.iter().map(Vec::len).sum::<usize>()
        );
    }
}
