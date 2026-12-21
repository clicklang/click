//! Typed Integer and algebraic inputs share an expression walk. Connections
//! use the selected machine carrier of each call slot. Integer name
//! reservation includes declarations in direct Integer fields, whereas an
//! Integer match scrutinee asks only for free names.
use super::retained_folds::{FoldVariableRead, common_variables};
use super::*;
use crate::kernel::primitives::structure::{
    BindingStack, Head, Operation, Payload, Read, Slot, Step, Visits, WalkError, WalkResult,
};

type Names = crate::persistent::PersistentSet<Variable>;

enum Projection<'a> {
    Expression(&'a mut SeenTerms),
    Integers {
        free: bool,
        seen: &'a mut SeenTerms,
        summaries: crate::id_hash::U64Map<Names>,
    },
}

struct Inputs<'a> {
    projection: Projection<'a>,
    variables: &'a mut BTreeSet<Variable>,
}

pub(in crate::kernel) fn collect_algebraic_root_bitvector_variables(
    root: &KernelTerm,
    variables: &mut BTreeSet<Variable>,
) {
    expression_inputs(root, variables, &mut SeenTerms::default());
}

pub(super) fn collect_integer_root_variables(
    root: &KernelTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    debug_assert_eq!(root.ty(), &KernelType::Integer);
    expression_inputs(root, variables, seen);
}

pub(super) fn expression_inputs(
    root: &KernelTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    Inputs {
        projection: Projection::Expression(seen),
        variables,
    }
    .collect(root);
}

pub(super) fn algebraic_integer_variables(root: &KernelTerm, free: bool) -> Names {
    let mut variables = BTreeSet::new();
    Inputs {
        projection: Projection::Integers {
            free,
            seen: &mut SeenTerms::default(),
            summaries: Default::default(),
        },
        variables: &mut variables,
    }
    .collect(root);
    variables
        .into_iter()
        .fold(Names::default(), |names, name| names.with_value(name))
}

pub(super) fn collect_integer_carrier_inputs(
    root: &KernelTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut SeenTerms,
) {
    Inputs {
        projection: Projection::Integers {
            free: false,
            seen,
            summaries: Default::default(),
        },
        variables,
    }
    .collect(root);
}

impl Inputs<'_> {
    fn collect(&mut self, root: &KernelTerm) {
        match root.fold_scoped(self) {
            Ok(()) => {}
            Err(WalkError::Work) if crate::instrumentation::checked_collection_exhausted() => {}
            Err(error) => unreachable!("unclassified algebraic input: {error:?}"),
        }
    }

    fn expression(&mut self, root: &KernelTerm) -> WalkResult<Step<()>> {
        let variables = &mut *self.variables;
        if let Some(slot) = root.written_scalar_slot() {
            collect_retained_expression_bitvector_variables(slot, variables);
            return Ok(Step::Done(()));
        }
        if matches!(
            root.ty(),
            KernelType::Algebraic(_) | KernelType::ArrayRef(_)
        ) && let Some(argument) = root.written_argument()
        {
            collect_argument_bitvector_variables(argument, variables);
            return Ok(Step::Done(()));
        }
        match (root.ty(), root.node().layer().head) {
            (KernelType::Integer, head) => {
                let Projection::Expression(seen) = &mut self.projection else {
                    unreachable!()
                };
                if !seen.insert(SharedIntegerTerm::from_root(root.clone()).id()) {
                    return Ok(Step::Done(()));
                }
                match head {
                    Head::Atom => {}
                    Head::Variable(v) => {
                        variables.insert(v);
                    }
                    Head::Observe(_) => {
                        let observation = root
                            .exact_shared_integer_observation()
                            .ok_or(WalkError::Opaque)?;
                        collect_machine_term_variables(
                            observation.operand_view(),
                            EXECUTION_CEILING_ONLY.with(std::cell::Cell::get),
                            variables,
                        );
                    }
                    Head::Fold(_) | Head::Match(_) => {
                        retained_folds::collect_integer_scope_variables(
                            root,
                            FoldVariableRead::ExpressionFree,
                            variables,
                        );
                    }
                    Head::Integer(_) | Head::If | Head::Call(_) => return Ok(Step::Descend),
                    Head::Input(Payload::Descriptor) => {
                        let argument = root.written_argument().ok_or(WalkError::Opaque)?;
                        collect_integer_call_argument_variables(
                            std::slice::from_ref(argument),
                            variables,
                            seen,
                        );
                    }
                    _ => return Err(WalkError::Invalid),
                }
            }
            (KernelType::Algebraic(_), Head::Atom) => {}
            (KernelType::Algebraic(_), Head::Variable(name)) => {
                if collecting_connection_variables() {
                    variables.insert(name);
                }
            }
            (KernelType::Algebraic(_), Head::Input(Payload::Read(read @ Read::Algebraic(_)))) => {
                let (point, address, kind) = read.parts(root.ty());
                collect_machine_read_variables(
                    point,
                    address.written().expect("retained read address"),
                    kind,
                    variables,
                );
            }
            (KernelType::Algebraic(_), Head::Match(matched)) => {
                for binding in matched.arms.iter().flat_map(|arm| &arm.bindings) {
                    binding.fold_scoped(self)?;
                }
                return Ok(Step::Descend);
            }
            (
                KernelType::Algebraic(_),
                Head::Constructor(_) | Head::Package(_) | Head::If | Head::AlgebraicCall(_),
            )
            | (_, Head::Parameter) => return Ok(Step::Descend),
            (KernelType::ArrayRef(_), Head::Array(point)) => {
                if let Some(point) = point {
                    collect_read_point(&point.seen_memory(), variables);
                }
                return Ok(Step::Descend);
            }
            (KernelType::Program(ty), head) if ty.is_pointer() => {
                if matches!(head, Head::If) {
                    return Ok(Step::Descend);
                }
                if let Some(pointer) = root.pointer_payload() {
                    collect_shared_pointer_bitvector_variables(pointer, variables);
                }
            }
            (KernelType::Program(ProgramType::Void), _) => {}
            (KernelType::Program(ProgramType::Float32 | ProgramType::Float64), _) => {
                collect_float_variables(root, FoldVariableRead::ExpressionFree, variables);
            }
            (KernelType::Bool, _) => {
                collect_boolean_bitvector_variables(BooleanOperandView::Shared(root), variables)
            }
            (KernelType::Program(_), _) => {
                collect_machine_term_variables(MachineOperandView::Shared(root), false, variables)
            }
            _ => return Err(WalkError::Invalid),
        }
        Ok(Step::Done(()))
    }
}

impl Operation for Inputs<'_> {
    type Value = ();
    fn visits(&self) -> Visits {
        Visits::Intrinsic
    }

    fn checkpoint(&mut self, _: usize) -> WalkResult<()> {
        if checked_collection_checkpoint() {
            Err(WalkError::Work)
        } else {
            Ok(())
        }
    }

    fn input(&mut self, parent: &KernelTerm, slot: Slot<'_>) -> WalkResult<Option<()>> {
        match (&mut self.projection, parent.node().layer().head) {
            (Projection::Expression(_), Head::If)
                if slot.index == 0 && parent.ty() == &KernelType::Integer =>
            {
                let condition =
                    StoredConditionTerm::from_root(slot.value.clone()).ok_or(WalkError::Invalid)?;
                collect_stored_condition_bitvector_variables(&condition, self.variables);
            }
            (Projection::Expression(seen), Head::Call(_))
                if parent.ty() == &KernelType::Integer
                    && slot.value.written_scalar_slot().is_none()
                    && let Some(descriptor) = slot.value.written_argument() =>
            {
                collect_integer_call_argument_variables(
                    std::slice::from_ref(descriptor),
                    self.variables,
                    seen,
                );
            }
            (Projection::Expression(_), Head::AlgebraicCall(call))
                if let Some(word) = &call.shared_machine_arguments[slot.index] =>
            {
                collect_machine_bitvector_variables(word, self.variables);
            }
            (Projection::Integers { summaries, .. }, Head::AlgebraicCall(_))
                if !matches!(slot.value.ty(), KernelType::Algebraic(_)) =>
            {
                self.variables.extend(
                    common_variables(slot.value, FoldVariableRead::IntegerFree, summaries)
                        .iter()
                        .copied(),
                );
            }
            (Projection::Integers { free: false, .. }, Head::Call(_))
                if parent.ty() == &KernelType::Integer
                    && slot.value.ty() != &KernelType::Integer => {}
            _ => return Ok(None),
        }
        Ok(Some(()))
    }

    fn enter(&mut self, term: &KernelTerm, _: &BindingStack) -> WalkResult<Step<()>> {
        let Projection::Integers {
            free,
            seen,
            summaries,
        } = &mut self.projection
        else {
            return self.expression(term);
        };
        let head = term.node().layer().head;
        if !*free && term.ty() == &KernelType::Integer {
            if let Some(PureFunctionArgument::Integer(integer)) = term.written_argument() {
                integer.root().fold_scoped(self)?;
                return Ok(Step::Done(()));
            }
            if !seen
                .integer_carriers
                .insert(SharedIntegerTerm::from_root(term.clone()).id())
            {
                return Ok(Step::Done(()));
            }
        }
        match head {
            Head::If | Head::Constructor(_) | Head::Package(_) | Head::AlgebraicCall(_) => {
                return Ok(Step::Descend);
            }
            Head::Variable(_) if matches!(term.ty(), KernelType::Algebraic(_)) => {}
            _ if !*free && term.ty() == &KernelType::Integer => {
                match head {
                    Head::Variable(name) => {
                        self.variables.insert(name);
                    }
                    Head::Fold(fold) => {
                        for (name, ty) in fold.body_binders() {
                            if ty == KernelType::Integer {
                                self.variables.insert(name);
                            }
                        }
                    }
                    Head::Match(matched) => {
                        for binding in matched.arms.iter().flat_map(|arm| &arm.bindings) {
                            binding.fold_scoped(self)?;
                        }
                    }
                    Head::Input(_) => return Ok(Step::Done(())),
                    _ => {}
                }
                return Ok(Step::Descend);
            }
            _ => self.variables.extend(
                common_variables(term, FoldVariableRead::IntegerFree, summaries)
                    .iter()
                    .copied(),
            ),
        }
        Ok(Step::Done(()))
    }

    fn finish(&mut self, _: &KernelTerm, _: &BindingStack, _: Vec<()>) -> WalkResult<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms::{int32_variable, scaled_int32_root};
    use crate::kernel::{AlgebraicArgument, KernelTerm, Pointer, VerificationSession};

    #[test]
    fn retained_descriptor_respects_each_variable_projection_without_native_output() {
        use FoldVariableRead::*;
        let _session = VerificationSession::enter();
        let guard = KernelTerm::variable(KernelType::Bool, Variable(5300));
        let pointer = |offset| {
            let address = Address::symbolic(Variable(5301))
                .with_offset(scaled_int32_root(int32_variable(offset), 4));
            let ptr = Pointer::new(address, ProgramType::Int32.ptr());
            KernelTerm::shared_pointer_value(ptr.shared().clone())
        };
        let choice =
            KernelTerm::written_conditional([guard.clone(), pointer(5302), pointer(5303)]).unwrap();
        let number = KernelTerm::variable(KernelType::Integer, Variable(5304));
        let root = KernelTerm::algebraic_call(
            crate::kernel::AlgebraicType::parameter("Values".into()),
            "select_value".into(),
            vec![(choice, None), (number, None), (int32_variable(5305), None)],
        );
        let value = AlgebraicArgument::from_root(root.clone());
        let argument = PureFunctionArgument::Algebraic(value.clone());
        let before = crate::omt_census::conversion_count();
        for mode in [
            IntegerFree,
            MachineCapture,
            ExpressionFree,
            IntegerBinders,
            MachineBinders,
        ] {
            let mut found = BTreeSet::new();
            retained_folds::collect_argument(
                &argument,
                mode,
                &mut found,
                &mut SeenTerms::default(),
            );
            match mode {
                IntegerFree => assert_eq!(found, BTreeSet::from([Variable(5304)])),
                MachineCapture | ExpressionFree => {
                    assert!(found.contains(&Variable(5302)), "{mode:?} {found:?}");
                    assert!(found.contains(&Variable(5303)), "{mode:?} {found:?}");
                    assert!(found.contains(&Variable(5305)), "{mode:?} {found:?}");
                }
                IntegerBinders | MachineBinders => assert!(found.is_empty()),
            }
        }
        let mut names = BTreeSet::new();
        collect_free_integer_arguments(
            std::slice::from_ref(&argument),
            &mut names,
            &mut Default::default(),
        );
        assert_eq!(names, BTreeSet::from([Variable(5304)]));
        assert_eq!(
            collect_scope_summary_in_argument(&argument, &mut Default::default()).max,
            5305
        );

        let expected = [
            AlgebraicTermNode::guard_carrier(guard),
            int32_variable(5302),
            int32_variable(5303),
            int32_variable(5305),
        ];
        let mut operands = BTreeSet::new();
        value.for_each_machine_operand(|word| {
            operands.insert(word.id());
        });
        assert_eq!(operands, expected.each_ref().map(KernelTerm::id).into());
        assert_eq!(crate::omt_census::conversion_count(), before);
    }
}
