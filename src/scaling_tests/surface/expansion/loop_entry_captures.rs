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
                    arguments: vec![].into(),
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
