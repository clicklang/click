// Scaling tests of src/surface/validation/declaration_expansion.rs.
use super::*;

#[test]
fn step_proof_expansion_shares_the_resource_path_and_borrows_the_goal() {
    use crate::surface::{CLICK_PROPOSITION_NODES_COPIED, bool_literal};
    let _session = crate::kernel::VerificationSession::enter();
    for size in [16, 64, 256] {
        let scope = authority_test_scope(ResourceKind::Composite, InterfaceType::Int32.ptr(), true);
        let mut goal = SyntaxProposition::Value(bool_literal(true));
        for i in 0..size {
            let id = InstanceId::from_variable(Variable(i));
            scope.record_child(id, "cell");
            scope
                .selected_arms
                .borrow_mut()
                .insert((id, "tree".into()), "Node".into());
            goal = SyntaxProposition::Not(Box::new(goal));
        }
        let saved = Arc::new(scope.snapshot());
        let opened = saved.open();
        assert!(Arc::ptr_eq(&scope.definitions, &opened.definitions));
        assert!(
            scope
                .families
                .borrow()
                .shares_root_with(&opened.families.borrow())
        );
        assert!(
            scope
                .selected_arms
                .borrow()
                .shares_root_with(&opened.selected_arms.borrow())
        );
        assert!(opened.family_log.borrow().is_empty());
        let first = InstanceId::from_variable(Variable(0));
        scope.record_field_binder(first);
        assert_eq!(opened.instance_resource(first).as_deref(), Some("cell"));

        let goal = SyntaxProposition::ForAll {
            click_type: ClickType::Integer,
            name: "i".into(),
            written_name: None,
            body: Box::new(goal),
        };
        let proof = StepBody {
            scope: Some(saved),
            tactics: vec![ProofTactic::IntroBlock {
                binder: None,
                body: vec![ProofTactic::Close],
            }],
        };
        let before = CLICK_PROPOSITION_NODES_COPIED.get();
        proof.expand_for_goal(&goal).unwrap();
        assert_eq!(CLICK_PROPOSITION_NODES_COPIED.get(), before);
    }
}
