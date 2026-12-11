use super::*;

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_00")]
fn omitted_ensure_proof_uses_default_prover() {
    let source = FILL3_CLICK.replace(" by close()", "");
    let file = parse(&source).expect("sidecar should parse omitted proof clause");
    let ensure = &file.function_blocks()[0].ensures()[0];

    assert!(ensure.proof().uses_implicit_tail());
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_00")]
fn parses_grouped_function_proof() {
    let source = r#"
            verifying "set.c";

            int32 set(int32 p[], int32 value) {
                owns p[0..1];
                ensures result == value;
                ensures p[0] == value;
            } by {
                step_until(function.exit);
                close();
            }
        "#;
    let file = parse(source).expect("grouped function proof should parse");
    let function = &file.function_blocks()[0];

    assert_eq!(
        function.grouped_proof().and_then(SourceProof::tactics),
        Some(
            [
                ProofTactic::ExecuteUntil(ExecutionPoint::FUNCTION_EXIT),
                ProofTactic::Close
            ]
            .as_slice()
        )
    );
    assert!(matches!(
        function.ensures()[0].proof(),
        SourceProof::Default
    ));
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_00")]
fn rejects_a_grouped_proof_that_proves_no_claim() {
    let source = r#"
            verifying "identity.c";

            int32 identity(int32 value) {
                ensures result == value by { step_until(function.exit); }
            } by {
                step_until(function.exit);
                close();
            }
        "#;
    let error = parse(source).expect_err("a grouped proof must prove some claim");

    assert!(
        error
            .message()
            .contains("this grouped function proof proves no claim")
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_00")]
fn a_grouped_proof_covers_only_claims_without_their_own_proof() {
    let source = r#"
            verifying "identity.c";

            int32 identity(int32 value) {
                ensures result == value by { step_until(function.exit); }
                ensures result >= value;
                ensures result <= value;
            }
        "#;
    let file = parse(source).expect("omitted and written claim proofs should parse");
    let function = &file.function_blocks()[0];

    assert_eq!(function.grouped_proof(), None);
    assert_eq!(
        function.covering_proof(),
        Some(&SourceProof::Tactic(SmartTactic::ImplicitTail))
    );
    assert!(!function.covers_claim_proof(function.ensures()[0].proof()));
    assert!(function.covers_claim_proof(function.ensures()[1].proof()));
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_01")]
fn grouped_function_proof_checks_every_claim() {
    let c_source = r#"
            int32 identity(int32 value) {
                return value;
            }
        "#;
    let click_source = r#"
            verifying "identity.c";

            int32 identity(int32 value) {
                ensures result == value;
                ensures result != value;
            }
        "#;
    let error = verify_c_sources(click_source, &[("identity.c", c_source)])
        .expect_err("every grouped postcondition must be checked");

    assert!(
        error
            .message()
            .contains(&crate::surface::claim_labels::claim(
                click_source,
                &[("identity.c", c_source)],
                "ensures result != value"
            )),
        "unexpected error: {}",
        error.message()
    );
    assert!(
        error.message().contains("unclosed goal: result != value"),
        "unexpected error: {}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_01")]
fn grouped_function_certificates_share_finalized_specification() {
    let c_source = r#"
            int32 set(int32 p[], int32 value) {
                p[0] = value;
                return value;
            }
        "#;
    let click_source = r#"
            verifying "set.c";

            int32 set(int32 p[], int32 value) {
                owns p[0..1];
                ensures result == value;
                ensures p[0] == value;
            }
        "#;
    let verified = verify_c_sources(click_source, &[("set.c", c_source)])
        .expect("grouped function should verify");
    let specifications = verified
        .iter()
        .filter(|theorem| theorem.function_block.signature().name() == "set")
        .map(|theorem| &theorem.specification)
        .collect::<Vec<_>>();

    assert_eq!(specifications.len(), 3);
    assert!(specifications.windows(2).all(|pair| pair[0] == pair[1]));
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_01")]
fn grouped_solve_completes_the_proof_execution_without_a_body_rerun() {
    let c_source = r#"
            int32 set(int32 p[], int32 value) {
                p[0] = value;
                return value;
            }
        "#;
    let click_source = r#"
            verifying "set.c";

            int32 set(int32 p[], int32 value) {
                owns p[0..1];
                ensures result == value;
                ensures p[0] == value;
            }
        "#;
    let _ = crate::kernel::take_checked_function_body_execution_count();
    let verified = verify_c_sources(click_source, &[("set.c", c_source)])
        .expect("grouped solve proof should verify");
    let expected_tactics = [ProofTactic::SmartExecute, ProofTactic::ImplicitSolve];

    assert_eq!(verified.len(), 3);
    assert!(
        verified
            .iter()
            .all(|theorem| theorem.proof_tactics() == Some(expected_tactics.as_slice()))
    );
    assert_eq!(
        crate::kernel::take_checked_function_body_execution_count(),
        0,
        "claim certification and final contract certification should complete the retained statement evidence"
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_01")]
fn grouped_resource_predicate_proof_completes_without_a_body_rerun() {
    let c_source = r#"
            int32 return_zero(int32 p[]) {
                return 0;
            }
        "#;
    let click_source = r#"
            predicate zero_at(p: int32[]) {
                p[0] == 0
            }

            resource zero_cell(p: int32*) {
                owns p[0..1];
                fact zero_at(p);
            }

            verifying "return_zero.c";

            int32 return_zero(int32 p[]) {
                owns zero_cell(p);
                ensures result == 0;
            }
        "#;

    let _ = crate::kernel::take_checked_function_body_execution_count();
    let verified = verify_c_sources(click_source, &[("return_zero.c", c_source)])
        .expect("resource predicate proof should verify");

    assert_eq!(verified.len(), 2);
    assert_eq!(
        crate::kernel::take_checked_function_body_execution_count(),
        0,
        "named resource facts and their unfolded authority should permit direct completion of the proof evidence"
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_02")]
fn parses_proof_tactic_script() {
    let source = FILL3_CLICK.replace("== 2;", "== 2 by { step_until(function.exit); close(); }");
    let file = parse(&source).expect("explicit proof script should parse");
    let ensure = &file.function_blocks()[0].ensures()[0];

    assert_eq!(
        ensure.proof().tactics(),
        Some(
            [
                ProofTactic::ExecuteUntil(ExecutionPoint::FUNCTION_EXIT),
                ProofTactic::Close
            ]
            .as_slice()
        )
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_02")]
fn parses_composite_resource_definition() {
    let source = r#"
            abstract resource socket_open(fd: int32);

            resource uncalled(flag: int32*) {
                owns socket_open(7);
                owns flag[0..1];
                fact flag[0] == 0;
            }
        "#;
    let file = parse(source).expect("composite resource should parse");
    let resource = &file.resource_definitions()[1];
    let composite_body = resource
        .composite_body()
        .expect("resource should have composite body");

    assert_eq!(resource.name(), "uncalled");
    assert_eq!(
        resource.parameters(),
        &[FunctionParameter {
            click_type: ClickType::Program(InterfaceType::Int32Pointer),
            name: "flag".to_string(),
            struct_name: None,
            function_pointer_signature: None,
            constant: false,
            pointee_constant: false,
            reference: false,
        }]
    );
    assert_eq!(
        composite_body.contains(),
        &[
            ResourceClause::Declared {
                type_schema: None,
                resource_type_arguments: Vec::new(),
                resource_arguments: Vec::new(),
                access: ResourceAccessMode::Own,
                kind: ResourceKind::Token,
                name: "socket_open".to_string(),
                arguments: vec![current_int(7)],
                parameter_types: vec![InterfaceType::Int32],
            },
            ResourceClause::OwnMemory(ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: ProgramExpression::Variable(("flag".to_string()).into()),
                start: ProgramExpression::value(int32(0)),
                end: ProgramExpression::value(int32(1)),
                surface: ContractSegmentSurface::Range {
                    base: current_var("flag"),
                    start: current_int(0),
                    end: current_int(1),
                },
            })
        ]
    );
    assert_eq!(composite_body.facts().len(), 1);
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_02")]
fn parses_resource_observe_unfold_and_fold_tactics() {
    let source = r#"
            resource uncalled(flag: int32*) {
                owns flag[0..1];
            }

            verifying "identity.c";

            int32 identity(int32* flag) {
                owns uncalled(flag) by {
                    observe(uncalled(flag));
                    unfold(uncalled(flag));
                    step_until(function.exit);
                    fold(uncalled(flag));
                }
            }
        "#;
    let file = parse(source).expect("resource tactics should parse");
    let ensure = &file.function_blocks()[0].ensures()[0];

    assert_eq!(
        ensure.proof().tactics(),
        Some(
            [
                ProofTactic::ObserveResource(ResourceClause::Declared {
                    type_schema: None,
                    resource_type_arguments: Vec::new(),
                    resource_arguments: Vec::new(),
                    access: ResourceAccessMode::View,
                    kind: ResourceKind::Composite,
                    name: "uncalled".to_string(),
                    arguments: vec![current_var("flag")],
                    parameter_types: vec![InterfaceType::Int32Pointer],
                }),
                ProofTactic::UnfoldResource(ResourceClause::Declared {
                    type_schema: None,
                    resource_type_arguments: Vec::new(),
                    resource_arguments: Vec::new(),
                    access: ResourceAccessMode::Own,
                    kind: ResourceKind::Composite,
                    name: "uncalled".to_string(),
                    arguments: vec![current_var("flag")],
                    parameter_types: vec![InterfaceType::Int32Pointer],
                }),
                ProofTactic::ExecuteUntil(ExecutionPoint::FUNCTION_EXIT),
                ProofTactic::FoldResource(ResourceClause::Declared {
                    type_schema: None,
                    resource_type_arguments: Vec::new(),
                    resource_arguments: Vec::new(),
                    access: ResourceAccessMode::Own,
                    kind: ResourceKind::Composite,
                    name: "uncalled".to_string(),
                    arguments: vec![current_var("flag")],
                    parameter_types: vec![InterfaceType::Int32Pointer],
                }),
            ]
            .as_slice()
        )
    );
}

/// The step names its callee, not its call, so the produced instance's
/// resource argument is the call's argument, which the step binds as
/// `out.p` when it runs.
#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_02")]
fn produced_call_output_is_a_resource_unfold_target() {
    let source = r#"
            resource parent(p: int32*) {
                field tag: int32;
                owns p[0..1];
            }

            verifying "parent.c";

            void make(int32* p) {
                produces out: parent(p);
            }

            void caller(int32* q) {
                ensures q == q;
            } by {
                let { out: out } = step(make);
                unfold(out);
            }
        "#;
    let file = parse(source).expect("produced resource output should parse");
    let proof = file
        .function_blocks()
        .iter()
        .find(|function| function.signature().name() == "caller")
        .and_then(FunctionBlock::grouped_proof)
        .and_then(SourceProof::tactics)
        .expect("caller should have a grouped proof");

    let ProofTactic::UnfoldResource(ResourceClause::Named { binding, resource }) = &proof[1] else {
        panic!("produced output should be an unfoldable named resource");
    };
    // The step names its function, so the instance's arguments are the
    // call's, which the held instance records: the target names it by
    // binder only, with no invented name for the argument.
    assert!(binding.from_call);
    assert!(matches!(
        resource.as_ref(),
        ResourceClause::Declared {
            name,
            arguments,
            ..
        } if name == "parent" && arguments.is_empty()
    ));
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_03")]
fn parses_resource_verb_function_clauses() {
    let source = r#"
            abstract resource socket_open(fd: int32);

            verifying "identity.c";

            int32 identity(int32* flag) {
                owns flag[0..1];
                views socket_open(7);
                consumes socket_open(8);
                produces socket_open(9);
            }
        "#;
    let file = parse(source).expect("resource verb clauses should parse");
    let function = &file.function_blocks()[0];

    assert_eq!(
        function.requires(),
        &[
            Requirement::Resource(ResourceClause::OwnMemory(ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: ProgramExpression::Variable(("flag".to_string()).into()),
                start: ProgramExpression::value(int32(0)),
                end: ProgramExpression::value(int32(1)),
                surface: ContractSegmentSurface::Range {
                    base: current_var("flag"),
                    start: current_int(0),
                    end: current_int(1),
                },
            })),
            Requirement::Resource(ResourceClause::Declared {
                type_schema: None,
                resource_type_arguments: Vec::new(),
                resource_arguments: Vec::new(),
                access: ResourceAccessMode::View,
                kind: ResourceKind::Token,
                name: "socket_open".to_string(),
                arguments: vec![current_int(7)],
                parameter_types: vec![InterfaceType::Int32],
            }),
            Requirement::Resource(ResourceClause::Declared {
                type_schema: None,
                resource_type_arguments: Vec::new(),
                resource_arguments: Vec::new(),
                access: ResourceAccessMode::Own,
                kind: ResourceKind::Token,
                name: "socket_open".to_string(),
                arguments: vec![current_int(8)],
                parameter_types: vec![InterfaceType::Int32],
            }),
        ]
    );
    assert_eq!(
        function.ensures(),
        &[
            EnsureClause {
                refinement: None,
                proof_bindings: Vec::new(),
                proof_goal: None,
                name: None,
                ensure: Ensure::Resource(ResourceClause::OwnMemory(ContractSegment {
                    element_type: None,
                    uninitialized: false,
                    state: ContractSegmentState::Current,
                    base: ProgramExpression::Variable(("flag".to_string()).into()),
                    start: ProgramExpression::value(int32(0)),
                    end: ProgramExpression::value(int32(1)),
                    surface: ContractSegmentSurface::Range {
                        base: current_var("flag"),
                        start: current_int(0),
                        end: current_int(1),
                    },
                })),
                proof: SourceProof::Default,
                borrowed: true,
                view_source: None,
                condition: None,
            },
            EnsureClause {
                refinement: None,
                proof_bindings: Vec::new(),
                proof_goal: None,
                name: None,
                ensure: Ensure::Resource(ResourceClause::Declared {
                    type_schema: None,
                    resource_type_arguments: Vec::new(),
                    resource_arguments: Vec::new(),
                    access: ResourceAccessMode::Own,
                    kind: ResourceKind::Token,
                    name: "socket_open".to_string(),
                    arguments: vec![current_int(9)],
                    parameter_types: vec![InterfaceType::Int32],
                }),
                proof: SourceProof::Default,
                borrowed: false,
                view_source: None,
                condition: None,
            },
        ]
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_03")]
fn rejects_redundant_exact_premise_forms_with_migrations() {
    let old_derive = r#"
        theorem legacy(x: int32) {
            requires x == x;
            ensures x == x by {
                derive(x == x) using {
                    x == x;
                }
            }
        }
    "#;
    let error = parse(old_derive).expect_err("removed derive tactic should be rejected");
    assert!(
        error.message().contains("unknown tactic `derive`"),
        "{}",
        error.message()
    );

    let old_fact_prefix = r#"
        theorem legacy(x: int32) {
            requires x == x;
            ensures x == x by {
                deduce(
                    fact x == x
                );
            }
        }
    "#;
    parse(old_fact_prefix).expect_err("deduce takes proposition arguments without a fact prefix");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by basic_tactics_batch_03")]
fn rejects_c_style_click_native_binders_with_migrations() {
    for source in [
        "predicate legacy(int32 x) { x == x }",
        "function legacy(int32 x) -> int32 { x }",
        "theorem legacy() { ensures forall (int32 k) { k == k }; }",
        "theorem legacy() { ensures exists (int32 k) { k == k }; }",
    ] {
        let error = parse(source).expect_err("C-style Click-native binder should be rejected");
        assert!(
            error.message().contains("name: type"),
            "{}",
            error.message()
        );
    }
}

#[cfg(feature = "fast-gate")]
test_batches! {
    file: "basic_tactics.rs",
    marker: "basic_tactics_batch_",
    basic_tactics_batch_00: [
        omitted_ensure_proof_uses_default_prover,
        parses_grouped_function_proof,
        rejects_a_grouped_proof_that_proves_no_claim,
        a_grouped_proof_covers_only_claims_without_their_own_proof,
    ],
    basic_tactics_batch_01: [
        grouped_function_proof_checks_every_claim,
        grouped_function_certificates_share_finalized_specification,
        grouped_solve_completes_the_proof_execution_without_a_body_rerun,
        grouped_resource_predicate_proof_completes_without_a_body_rerun,
    ],
    basic_tactics_batch_02: [
        parses_proof_tactic_script,
        parses_composite_resource_definition,
        parses_resource_observe_unfold_and_fold_tactics,
        produced_call_output_is_a_resource_unfold_target,
    ],
    basic_tactics_batch_03: [
        parses_resource_verb_function_clauses,
        rejects_redundant_exact_premise_forms_with_migrations,
        rejects_c_style_click_native_binders_with_migrations,
    ],
}

/// Substituting a literal into `x | 2684354560u32`, or into the `int32`
/// operation `x + 2` through `to_integer(x)`, leaves an operation on two
/// written literals. The rewritten goal folds it with lowering's
/// constructor, so it states the value and lowers back to itself.
#[test]
fn a_rewrite_that_leaves_two_literals_folds_as_lowering_does() {
    for (mdtest, folded) in [
        (
            "mdtests/a_rewrite_that_leaves_two_literals_folds_as_lowering_does.md",
            "2707161783u32 == y",
        ),
        (
            "mdtests/an_integer_rewrite_that_leaves_two_literals_folds_as_lowering_does.md",
            "2 == y",
        ),
    ] {
        let (source, programs) = crate::surface::tests::expansion_tests::mdtest_sources(mdtest);
        let programs = programs
            .iter()
            .map(|(name, text)| (name.as_str(), text.as_str()))
            .collect::<Vec<_>>();
        let lines = crate::surface::proof::capture_raise_lower_audit(|| {
            verify_c_sources(&source, &programs).unwrap();
        });
        // Fields: outcome, role, kind, claim, tactic, origin, raised spelling.
        let rewritten = lines
            .iter()
            .map(|line| line.split('\t').collect::<Vec<_>>())
            .filter(|fields| fields.get(4) == Some(&"rewrite"))
            .collect::<Vec<_>>();
        assert!(
            rewritten
                .iter()
                .any(|fields| fields.get(6) == Some(&folded)),
            "{mdtest}: the rewritten goal states `{folded}`: {lines:#?}"
        );
        assert!(
            rewritten.iter().all(|fields| fields[0] == "same"),
            "{mdtest}: the rewritten goal round-trips: {rewritten:#?}"
        );
    }
}
