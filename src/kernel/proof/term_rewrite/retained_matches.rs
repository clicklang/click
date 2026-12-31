//! Scoped rewrites of retained match payloads. Constructor selection is a
//! separate checking step; this walk preserves arm order and body scopes.
use super::*;

/// Capture reservations include every declaration and every result family.
/// Walk retained algebraic match children directly; exporting each nested
/// prefix would both lose sharing and duplicate the source scan.
pub(super) fn collect_match_carriers(matched: &KernelMatch, variables: &mut CarrierVariables) {
    let mut seen = BTreeSet::new();
    collect_typed_operand_carriers_seen(&matched.arguments, variables, &mut seen);
    for arm in &matched.arms {
        if variables.exhausted() {
            return;
        }
        collect_typed_operand_carriers_seen(&arm.bindings, variables, &mut seen);
    }
}

fn retained_match_replacements(
    arm: &KernelMatchArm,
    constructor: &KernelConstructor,
    schema: &AlgebraicVariantType,
    export: &mut KernelTermExport,
) -> Option<MatchFieldReplacements> {
    if arm.bindings.len() != constructor.fields.len() {
        return None;
    }
    let mut replacements = MatchFieldReplacements::default();
    for ((binding, field), expected) in arm
        .bindings
        .iter()
        .zip(&constructor.fields)
        .zip(&schema.fields)
    {
        if let (KernelTermNode::Variable(variable), AlgebraicValueType::Program(carrier)) =
            (binding.node(), expected)
            && binding.ty() == &KernelType::Program(*carrier)
            && field.ty() == binding.ty()
            && field.is_shared_machine_operand()
            && let Some(value) = StoredMachineTerm::from_root(field.clone())
        {
            let replacement = TypedProgramValueReplacement::Machine(value);
            if replacements.0.insert(*variable, replacement).is_some() {
                return None;
            }
        } else if let (
            KernelTermNode::Variable(variable),
            AlgebraicValueType::Application(_) | AlgebraicValueType::Parameter(_),
            KernelType::Algebraic(ty),
        ) = (binding.node(), expected, binding.ty())
            && ty.value_type() == *expected
            && field.ty() == binding.ty()
        {
            // The field's interned term is the replacement: no export, and
            // each use inserts the same handle.
            if replacements.2.insert(*variable, field.clone()).is_some() {
                return None;
            }
        } else {
            let field = constructor.checked_native_field(field, expected, export)?;
            let binding = KernelMatchArm::export_binding(binding, export).ok()?;
            insert_match_field(&mut replacements, &binding, &field, expected)?;
        }
    }
    Some(replacements)
}

impl TermRewrite<'_> {
    pub(in crate::kernel::proof) fn reduce_known_int32_match(
        operand: MachineOperandView<'_>,
    ) -> Option<KernelTerm> {
        let matched = match operand {
            MachineOperandView::Shared(root) => {
                let KernelTermNode::Match(matched) = root.node() else {
                    return None;
                };
                if !matches!(matched.arguments[0].node(), KernelTermNode::Constructor(_))
                    || !matched
                        .arms
                        .iter()
                        .zip(&matched.arguments[1..])
                        .all(|(arm, body)| {
                            MachineOperandView::Shared(body).word32_constant().is_some()
                                || matches!(body.node(), KernelTermNode::Variable(_))
                                    && arm.bindings.contains(body)
                        })
                {
                    return None;
                }
                matched
            }
        };
        Self::reduce_constructor_match(matched)
    }

    pub(crate) fn reduce_known_integer_match(
        term: &SharedIntegerTerm,
    ) -> Option<SharedIntegerTerm> {
        let KernelTermNode::Match(matched) = term.root().node() else {
            return None;
        };
        if !matches!(matched.arguments[0].node(), KernelTermNode::Constructor(_)) {
            return None;
        }
        SharedIntegerTerm::from_operand(&Self::reduce_constructor_match(matched)?)
    }

    pub(crate) fn retained_match(
        &mut self,
        matched: &KernelMatch,
    ) -> Result<KernelMatch, RewriteRefusal> {
        let result = self.retained_match_in(matched);
        self.refusal_observed.set(true);
        result
    }

    pub(super) fn retained_match_in(
        &mut self,
        matched: &KernelMatch,
    ) -> Result<KernelMatch, RewriteRefusal> {
        let result = self.rewrite_retained_match_scopes(matched);
        if let Some(refusal) = self.refusal_status() {
            return Err(refusal);
        }
        result.ok_or(RewriteRefusal::UnsupportedScope)
    }

    pub(in crate::kernel) fn reduce_constructor_match(matched: &KernelMatch) -> Option<KernelTerm> {
        Self::empty().reduce_retained_match(matched).ok().flatten()
    }

    /// Select only a checked constructor and substitute its fields simultaneously.
    /// None means the existing checker has no reduction, including symbolic inputs.
    pub(crate) fn reduce_retained_match(
        &mut self,
        matched: &KernelMatch,
    ) -> Result<Option<KernelTerm>, RewriteRefusal> {
        let value = self.reduce_retained_match_in(matched);
        self.refusal_observed.set(true);
        match self.refusal_status() {
            Some(refusal) => Err(refusal),
            None => Ok(value),
        }
    }

    pub(super) fn reduce_retained_match_in(&mut self, matched: &KernelMatch) -> Option<KernelTerm> {
        let scrutinee = &matched.arguments[0];
        let KernelTermNode::Constructor(constructor) = scrutinee.node() else {
            return None;
        };
        let schema = constructor.checked_schema()?;
        let index = matched
            .arms
            .iter()
            .position(|arm| arm.variant == constructor.variant)?;
        let arm = &matched.arms[index];
        let body = &matched.arguments[index + 1];
        let replacements =
            retained_match_replacements(arm, constructor, schema, &mut self.fold_integer_bridge)?;
        self.substitute_match_replacements(replacements, |rewrite| rewrite.rewrite_operand(body))
    }

    /// The selected arm sees all constructor fields simultaneously. Propagate
    /// refusals before exposing a result to either machine representation.
    pub(super) fn substitute_match_fields<T>(
        &mut self,
        bindings: &[AlgebraicValue],
        fields: &[AlgebraicValue],
        types: &[AlgebraicValueType],
        body: impl FnOnce(&mut TermRewrite<'_>) -> Option<T>,
    ) -> Option<T> {
        if bindings.len() != fields.len() {
            return None;
        }
        self.substitute_match_replacements(match_field_replacements(bindings, fields, types)?, body)
    }

    fn substitute_match_replacements<T>(
        &mut self,
        (program, integer, algebraic): MatchFieldReplacements,
        body: impl FnOnce(&mut TermRewrite<'_>) -> Option<T>,
    ) -> Option<T> {
        let mut rewrite = TermRewrite::for_typed_variable_roots(
            &program,
            &integer,
            std::borrow::Cow::Borrowed(&algebraic),
        );
        let value = body(&mut rewrite);
        self.changed |= rewrite.changed;
        rewrite.refusal_observed.set(true);
        self.unsupported_integer_scope |= rewrite.unsupported_integer_scope;
        self.integer_work_exhausted |= rewrite.integer_work_exhausted;
        #[cfg(test)]
        {
            self.visits += rewrite.visits;
        }
        if self.refusal_status().is_some() {
            return None;
        }
        if value.is_some() {
            self.changed = true;
        }
        value
    }

    pub(super) fn rewrite_retained_match_value_in(
        &mut self,
        matched: &KernelMatch,
        retain_integer_match: bool,
    ) -> Option<KernelTerm> {
        let was_symbolic = !matches!(matched.arguments[0].node(), KernelTermNode::Constructor(_));
        let matched = match self.retained_match_in(matched) {
            Ok(matched) => matched,
            Err(_) => {
                if self.refusal_status().is_none() {
                    self.unsupported_integer_scope = true;
                }
                return None;
            }
        };
        let keep_algebraic = self.preserves_algebraic_matches()
            && matches!(&matched.result_type, KernelType::Algebraic(ty) if !ty.is_rigid())
            && !self.selects_array_application_arm(&matched, was_symbolic)?;
        if (renaming() && matches!(matched.result_type, KernelType::Program(_)))
            || keep_algebraic
            || (retain_integer_match && matched.retains_known_integer_comparison())
        {
            return Some(matched.into_term());
        }
        let reduced = self.reduce_retained_match_in(&matched);
        if self.refusal_status().is_some() {
            return None;
        }
        Some(reduced.unwrap_or_else(|| matched.into_term()))
    }

    // An array argument denotes a read. When rewriting turns a symbolic
    // scrutinee into a constructor, lowering this application evaluates
    // the selected arm. Preserve that rule for retained matches as well.
    fn selects_array_application_arm(
        &mut self,
        matched: &KernelMatch,
        was_symbolic: bool,
    ) -> Option<bool> {
        if !was_symbolic
            || self.algebraic.is_none()
            || MATCH_REDUCTION_SUSPENDED.with(std::cell::Cell::get)
            || !matches!(matched.arguments[0].node(), KernelTermNode::Constructor(_))
        {
            return Some(false);
        }
        for (_, body) in matched.scoped_arms() {
            self.visit();
            if self.checked_work_exhausted() {
                return None;
            }
            if let KernelTermNode::AlgebraicCall(call) = body.node() {
                for arg in &call.arguments {
                    self.visit();
                    if self.checked_work_exhausted() {
                        return None;
                    }
                    if matches!(arg.ty(), KernelType::ArrayRef(_)) {
                        return Some(true);
                    }
                }
            }
        }
        Some(false)
    }

    pub(super) fn reserve_retained_match_variables(&mut self, matched: &KernelMatch) -> Option<()> {
        self.ensure_replacement_carriers();
        if self.source_variables_reserved {
            return Some(());
        }
        let mut variables = self.new_carrier_variables();
        variables.reserve_guard_names =
            self.bitvector.is_some() && matches!(matched.result_type, KernelType::Program(_));
        collect_match_carriers(matched, &mut variables);
        self.reserve_source_variables(variables);
        (!self.checked_work_exhausted()).then_some(())
    }

    /// Match arms may share bodies across sibling requests. Reuse a result
    /// only within the same rewrite mode and lexical scope.
    pub(super) fn rewrite_match_root(
        &mut self,
        child: &KernelTerm,
        matched: &KernelMatch,
    ) -> Option<KernelTerm> {
        self.visit();
        if self.checked_work_exhausted() {
            return None;
        }
        // A typed operand may reach the same nested match through
        // both arms. Reuse it across those requests only when the
        // effective substitution and reduction policy are unchanged.
        let retain = child.ty() == &KernelType::Integer
            && MATCH_REDUCTION_SUSPENDED.with(std::cell::Cell::get);
        let (memo, frame) = self.rewrite_memo();
        let key = (child.id(), frame, RewritePolicy::for_match(retain));
        if let Some(value) = memo.borrow().get(&key).cloned() {
            return Some(value);
        }
        let value = self.rewrite_retained_match_value_in(matched, retain)?;
        if self.refusal_status().is_some() {
            return None;
        }
        memo.borrow_mut().insert(key, value.clone());
        Some(value)
    }

    fn rewrite_retained_match_scopes(&mut self, matched: &KernelMatch) -> Option<KernelMatch> {
        self.reserve_retained_match_variables(matched)?;
        let scrutinee = self.rewrite_operand(&matched.arguments[0])?;
        let mut arms = Vec::with_capacity(matched.arms.len());
        for (arm, body) in matched.scoped_arms() {
            let (retained, body) = self.in_match_scope(|rewrite, changes| {
                if !rewrite.prepare_match_bindings(arm.bindings.len()) {
                    return None;
                }
                let mut retained = arm.clone();
                for binding in &mut retained.bindings {
                    use crate::kernel::primitives::structure::{
                        carrier, declaration, renamed_declaration,
                    };
                    let Some((variable, ty)) = declaration(binding) else {
                        // A malformed arm is preserved as written. It binds
                        // no such variable and cannot select a constructor
                        // field in retained_match_replacements.
                        continue;
                    };
                    let mapped = rewrite.rewrite_match_binding(carrier(&ty), variable, changes)?;
                    if mapped != variable {
                        *binding = renamed_declaration(binding, mapped)?;
                    }
                }
                let body = if rewrite.conditions.is_some() {
                    body.clone()
                } else {
                    rewrite.rewrite_operand(body)?
                };
                Some((retained, body))
            })?;
            arms.push((retained, body));
            if self.checked_work_exhausted() {
                return None;
            }
        }
        matched.rewritten(scrutinee, arms)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms::machine_variable;

    fn constructor(datatype: &AlgebraicTerm, fields: Vec<KernelTerm>) -> KernelTerm {
        KernelConstructor::fixture(datatype.algebraic_type.clone(), "Arm".into(), fields)
            .into_term()
    }

    fn single_arm(
        scrutinee: KernelTerm,
        bindings: Vec<KernelTerm>,
        binding_names: BindingNames,
        body: KernelTerm,
    ) -> KernelMatch {
        KernelMatch::fixture(
            body.ty().clone(),
            scrutinee,
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings,
                    binding_names,
                },
                body,
            )],
        )
        .unwrap()
    }
    #[test]
    fn nested_projections_distinguish_a_local_field_from_a_free_input() {
        let _session = VerificationSession::enter();
        let record =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        let field = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(63901));
        let wrap = |word: KernelTerm| constructor(&record, vec![word]);
        let project = |value, body| {
            single_arm(value, vec![field.clone()], BindingNames::default(), body).into_term()
        };
        // Two unrelated projection arms may use the same generated name.
        // The first arm's local use cannot make it a free input of the source.
        let origin = KernelTermImport::default().algebraic(&record);
        let source = project(origin, wrap(field.clone()));
        let replacement = wrap(KernelTerm::int32_literal(9));
        let from = StoredAlgebraicTerm::from_root(source.clone()).unwrap();
        let to = StoredAlgebraicTerm::from_root(replacement.clone()).unwrap();
        let mut rewrite = TermRewrite::for_stored_algebraic(&from, &to);
        let before = crate::omt_census::conversion_count();
        let value = rewrite.shared_machine_operand(&project(source, field.clone()));
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(value.unwrap(), KernelTerm::int32_literal(9));
        assert_eq!(crate::omt_census::conversion_count(), before);

        // In the scrutinee the very same handle is free. A binder in the
        // destination must not let the outside equation rewrite a bound use.
        let free = project(wrap(field.clone()), wrap(field.clone()));
        let from = StoredAlgebraicTerm::from_root(free.clone()).unwrap();
        let mut rewrite = TermRewrite::for_stored_algebraic(&from, &to);
        let scoped = project(replacement, free);
        assert!(rewrite.rewrite_operand(&scoped).is_none());
        assert!(rewrite.refusal().is_some());
        assert_eq!(
            rewrite.exact_binder_mention(),
            Some("a match arm's binding")
        );
    }

    #[test]
    fn rewriting_a_scrutinee_selects_the_pointer_with_its_original_bounds() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        for (ty, class) in [
            (ProgramType::Int32.ptr(), None),
            (
                ProgramType::Int32.ptr(),
                Some(CAccessClass::Scalar(CScalarClass::Int)),
            ),
            (ProgramType::UInt8.slice().ptr(), None),
            (
                ProgramType::Function(crate::kernel::CallbackSignature::UNSPECIFIED).ptr(),
                None,
            ),
        ] {
            let _session = VerificationSession::enter();
            let declaration = match &class {
                Some(class) => AlgebraicValueType::ObjectPointer(ty, class.clone()),
                None => AlgebraicValueType::Program(ty),
            };
            let record = KernelMatch::test_scrutinee(vec![declaration]);
            let source = KernelTermImport::default().algebraic(&record);
            let pointer = |id| {
                let ProgramValue::Pointer(value) = ty.symbolic_binding(Variable(id)).unwrap()
                else {
                    unreachable!()
                };
                value.with_object_class(class.clone())
            };
            let root = |p: &Pointer| KernelTerm::shared_pointer_value(p.shared().clone());
            let binding = root(&pointer(984_001));
            let field = pointer(984_002).with_root_bounds();
            let field = if ty.is_function_pointer() {
                field
            } else {
                let address = field.address().with_offset(AddressOffset::constant(8));
                field.with_address(address)
            };
            let selected = constructor(&record, vec![root(&field)]);
            let term = single_arm(
                source.clone(),
                vec![binding.clone()],
                BindingNames::default(),
                binding,
            )
            .into_program_result();
            let from = StoredAlgebraicTerm::from_root(source).unwrap();
            let to = StoredAlgebraicTerm::from_root(selected).unwrap();
            let mut rewrite = TermRewrite::for_stored_algebraic(&from, &to);
            let rewritten = rewrite.rewrite_operand(&term).unwrap();
            assert_eq!(rewrite.refusal(), None);
            assert_eq!(rewritten.pointer_payload(), Some(field.shared()), "{ty:?}");

            // Offsets and views acquired after matching belong to the
            // occurrence. They cannot disappear with the scrutinee.
            if ty == ProgramType::Int32.ptr() {
                let narrowed = term
                    .pointer_payload()
                    .unwrap()
                    .with_subobject_width(12)
                    .export()
                    .unwrap();
                let displaced = narrowed.address().with_offset(AddressOffset::constant(4));
                let mut rewrite = TermRewrite::for_stored_algebraic(&from, &to);
                let view = rewrite
                    .rewrite_operand(&root(&narrowed.with_address(displaced)))
                    .unwrap();
                assert_eq!(rewrite.refusal(), None);
                let view = view.pointer_payload().unwrap().export().unwrap();
                assert_eq!(
                    view.address(),
                    &field.address().with_offset(AddressOffset::constant(12))
                );
                assert_eq!(view.provenance(), field.provenance());
                let bounds = view.bounds().unwrap();
                assert_eq!(bounds.start(), field.address());
                assert_eq!(bounds.width(), &KernelTerm::int32_literal(12));
            } else if ty.is_slice_pointer() {
                let count = KernelTerm::machine_word(MachineIntegerType::UInt64, 7);
                let resized = term
                    .pointer_payload()
                    .unwrap()
                    .export()
                    .unwrap()
                    .with_replaced_element_count(count.clone());
                let mut rewrite = TermRewrite::for_stored_algebraic(&from, &to);
                let view = rewrite.rewrite_operand(&root(&resized)).unwrap();
                assert_eq!(rewrite.refusal(), None);
                let view = view.pointer_payload().unwrap().export().unwrap();
                assert_eq!(view.as_ptr(), field.as_ptr());
                assert_eq!(view.element_count(), Some(&count));
            }
        }
    }

    #[test]
    fn known_machine_match_substitutes_the_exact_retained_wide_field() {
        for format in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
            let _session = crate::kernel::VerificationSession::enter();
            let carrier = format.program_type();
            let ty = KernelType::Program(carrier);
            let arm = |bindings| KernelMatchArm {
                variant: "Arm".into(),
                bindings,
                binding_names: Default::default(),
            };
            let symbolic =
                KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
            let field = KernelMatch::fixture(
                ty.clone(),
                symbolic,
                vec![(
                    arm(vec![]),
                    KernelTerm::variable(ty.clone(), Variable(996_022)),
                )],
            )
            .unwrap()
            .into_term();
            let binding = KernelTerm::variable(ty.clone(), Variable(996_023));
            for with_integer in [false, true] {
                let mut types = vec![AlgebraicValueType::Program(carrier)];
                let mut fields = vec![field.clone()];
                let mut bindings = vec![binding.clone()];
                if with_integer {
                    types.push(AlgebraicValueType::Integer);
                    fields.push(KernelTerm::variable(KernelType::Integer, Variable(996_024)));
                    bindings.push(KernelTerm::variable(KernelType::Integer, Variable(996_025)));
                }
                let datatype = KernelMatch::test_scrutinee(types);
                let known =
                    KernelConstructor::fixture(datatype.algebraic_type, "Arm".into(), fields)
                        .into_term();
                let matched =
                    KernelMatch::fixture(ty.clone(), known, vec![(arm(bindings), binding.clone())])
                        .unwrap();
                let exports = KernelTermExport::machine_export_count();
                let match_outputs = KernelMatch::scalar_output_count();
                let mut carriers = CarrierVariables::for_rewrite(false);
                collect_match_carriers(&matched, &mut carriers);
                assert!(carriers.program_values.contains(&Variable(996_022)));
                let reduced = TermRewrite::empty()
                    .reduce_retained_match(&matched)
                    .unwrap();
                assert_eq!(reduced, Some(field.clone()));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(KernelMatch::scalar_output_count(), match_outputs);
            }
        }
    }

    #[test]
    fn machine_match_comparison_rewrites_the_selected_payload_without_legacy_arms() {
        let _session = VerificationSession::enter();
        for format in crate::kernel::machine_integer::FORMATS {
            let carrier = format.program_type();
            let ty = KernelType::Program(carrier);
            let symbolic = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(carrier)]);
            let payload_id = Variable(996_026);
            let payload = KernelTerm::variable(ty.clone(), payload_id);
            let binding = KernelTerm::variable(ty.clone(), Variable(996_027));
            let other = if format == MachineIntegerType::UInt32 {
                KernelTerm::written_machine_literal(format, 3)
            } else {
                KernelTerm::variable(ty.clone(), Variable(996_028))
            };
            let known = constructor(&symbolic, vec![payload.clone()]);
            let symbolic = KernelTermImport::default().algebraic(&symbolic);
            for (scrutinee, expected) in [(&known, &payload), (&symbolic, &binding)] {
                let matched = KernelMatch::fixture(
                    ty.clone(),
                    scrutinee.clone(),
                    vec![(
                        KernelMatchArm {
                            variant: "Arm".into(),
                            bindings: vec![binding.clone()],
                            binding_names: Default::default(),
                        },
                        binding.clone(),
                    )],
                )
                .unwrap()
                .into_term();
                let predicate = StoredConditionTerm::written_machine_comparison_with_raw_reads(
                    format,
                    CompareRelation::LessThan,
                    [&matched, &other].map(MachineOperandView::Shared),
                );
                let exports = KernelTermExport::machine_export_count();
                let arm_outputs = KernelMatch::scalar_output_count();
                let result = TermRewrite::empty().rewrite_written_field(&predicate);
                let (actual_format, relation, [MachineOperandView::Shared(left), right]) = result
                    .producer_view()
                    .comparison()
                    .expect("rewritten comparison");
                assert_eq!(
                    (actual_format, relation),
                    (format, CompareRelation::LessThan)
                );
                if format == MachineIntegerType::UInt32 {
                    assert_eq!(
                        right.written_literal_bits(),
                        Some((MachineIntegerType::Int32, 3))
                    );
                } else {
                    assert_eq!(right.variable(), Some(&Variable(996_028)));
                }
                if scrutinee == &known {
                    assert_eq!(left, expected);
                } else {
                    let KernelTermNode::Match(matched) = left.node() else {
                        panic!("unknown scrutinee must preserve its arms");
                    };
                    assert_eq!(matched.arms[0].bindings, std::slice::from_ref(&binding));
                    assert_eq!(&matched.arguments[1], expected);
                }
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
            }
        }
    }

    #[test]
    fn written_match_comparisons_admit_both_wide_field_carriers() {
        let _session = VerificationSession::enter();
        let formats = [MachineIntegerType::Int128, MachineIntegerType::UInt128];
        let carriers = formats.map(MachineIntegerType::program_type);
        let bindings = [Variable(996_041), Variable(996_042)];
        let payloads = [Variable(996_043), Variable(996_044)];
        let fields = |values: [Variable; 2]| {
            formats
                .into_iter()
                .zip(values)
                .map(|(format, id)| machine_variable(format, id))
                .collect()
        };
        let symbolic =
            KernelMatch::test_scrutinee(carriers.map(AlgebraicValueType::Program).to_vec());
        let known = constructor(&symbolic, fields(payloads));
        let symbolic = KernelTermImport::default().algebraic(&symbolic);
        for (index, format) in formats.into_iter().enumerate() {
            let ty = KernelType::Program(format.program_type());
            let other = KernelTerm::variable(ty.clone(), Variable(996_045));
            for (scrutinee, expected) in [(&known, payloads[index]), (&symbolic, bindings[index])] {
                let word = single_arm(
                    scrutinee.clone(),
                    fields(bindings),
                    BindingNames::written(&["signed".into(), "unsigned".into()]),
                    machine_variable(format, bindings[index]),
                )
                .into_term();
                let exports = KernelTermExport::machine_export_count();
                let arm_outputs = KernelMatch::scalar_output_count();
                let fact = StoredConditionTerm::written_machine_comparison_with_raw_reads(
                    format,
                    CompareRelation::LessThan,
                    [
                        MachineOperandView::Shared(&word),
                        MachineOperandView::Shared(&other),
                    ],
                );
                let (_, _, [MachineOperandView::Shared(original), _]) =
                    fact.producer_view().comparison().unwrap();
                let KernelTermNode::Match(matched) = original.node() else {
                    panic!("retained original match");
                };
                for (binding, carrier) in matched.arms[0].bindings.iter().zip(carriers) {
                    assert_eq!(binding.ty(), &KernelType::Program(carrier));
                }
                let rewritten = TermRewrite::empty().rewrite_written_field(&fact);
                let (_, _, [MachineOperandView::Shared(result), _]) =
                    rewritten.producer_view().comparison().unwrap();
                let selected = if scrutinee == &known {
                    result
                } else {
                    let KernelTermNode::Match(matched) = result.node() else {
                        panic!("symbolic match");
                    };
                    &matched.arguments[1]
                };
                assert_eq!(selected.ty(), &ty);
                assert_eq!(
                    MachineOperandView::Shared(selected).variable(),
                    Some(&expected)
                );
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
                assert_eq!(original, &word);
                let arms = &matched.arms;
                assert_eq!(arms[0].binding_names.get(0), Some("signed"));
                assert_eq!(arms[0].binding_names.get(1), Some("unsigned"));
            }
        }
    }

    #[test]
    fn retained_int64_match_equality_uses_unsigned_order_premises() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let ty = KernelType::Program(format.program_type());
        let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
        let left = KernelMatch::fixture(
            ty.clone(),
            scrutinee,
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                },
                KernelTerm::variable(ty.clone(), Variable(996_029)),
            )],
        )
        .unwrap()
        .into_term();
        let right = KernelTerm::variable(ty, Variable(996_030));
        let [a, b] = [&left, &right].map(MachineOperandView::Shared);
        let comparison = StoredConditionTerm::written_machine_comparison_with_raw_reads(
            format,
            CompareRelation::Equal,
            [a, b],
        );
        let before = KernelTermExport::machine_export_count();
        let arm_outputs = KernelMatch::scalar_output_count();
        let facts = HashMap::from([
            (
                StoredConditionTerm::unsigned_word64_order_views(CompareRelation::LessEqual, a, b),
                true,
            ),
            (
                StoredConditionTerm::unsigned_word64_order_views(CompareRelation::LessThan, a, b),
                false,
            ),
        ]);
        let mut rewrite = TermRewrite::empty();
        rewrite.logical_conditions = Some(&facts);
        assert_eq!(
            rewrite
                .rewrite_written_field(&comparison)
                .producer_view()
                .constant(),
            Some(true)
        );
        assert!(!left.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
    }

    #[test]
    fn known_match_integer_address_uses_the_written_null_comparison() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let ty = KernelType::Program(format.program_type());
        let pointer = Pointer::new(
            Address::symbolic(Variable(996_031)),
            ProgramType::UInt8.ptr(),
        );
        let mut scrutinee = KernelMatch::test_scrutinee(vec![]);
        scrutinee.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![],
        };
        let matched = KernelMatch::fixture(
            ty,
            KernelTermImport::default().algebraic(&scrutinee),
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                },
                KernelTerm::rewritten_integer_address(format, &pointer, None),
            )],
        )
        .unwrap()
        .into_term();
        let zero = KernelTerm::written_machine_literal(MachineIntegerType::UInt64, 0)
            .with_machine_observation_type(format);
        let comparison = StoredConditionTerm::written_machine_comparison_with_raw_reads(
            format,
            CompareRelation::Equal,
            [&matched, &zero].map(MachineOperandView::Shared),
        );
        let expected = StoredConditionTerm::address_equal(pointer.address(), &Address::null());
        let before = KernelTermExport::machine_export_count();
        let arm_outputs = KernelMatch::scalar_output_count();
        let result = TermRewrite::empty().rewrite_written_field(&comparison);
        assert!(
            result
                .producer_view()
                .syntax_equal(expected.producer_view())
        );
        assert!(!matched.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
    }

    #[test]
    fn algebraic_rewrite_preserves_a_simple_int32_comparison_match_after_an_iota_read() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let ty = KernelType::Program(format.program_type());
        let from =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        let mut to = from.clone();
        to.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Program(crate::kernel::int32(7))],
        };
        let binding = KernelTerm::variable(ty.clone(), Variable(996_032));
        let original = KernelMatch::fixture(
            ty.clone(),
            KernelTermImport::default().algebraic(&from),
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![binding.clone()],
                    binding_names: Default::default(),
                },
                binding.clone(),
            )],
        )
        .unwrap()
        .into_term();
        let literal = KernelTerm::written_machine_literal(MachineIntegerType::UInt32, 7)
            .with_machine_observation_type(format);
        let comparison = StoredConditionTerm::written_machine_comparison_with_raw_reads(
            format,
            CompareRelation::Equal,
            [&original, &literal].map(MachineOperandView::Shared),
        );
        let before = KernelTermExport::machine_export_count();
        let arm_outputs = KernelMatch::scalar_output_count();

        let mut rewrite = TermRewrite::new(&from, &to);
        let reduced = rewrite
            .shared_machine_operand(&original)
            .expect("ordinary iota");
        assert_eq!(
            MachineOperandView::Shared(&reduced).word32_constant(),
            Some(7)
        );
        let result = rewrite.rewrite_written_field(&comparison);
        let (_, _, [MachineOperandView::Shared(left), right]) =
            result.producer_view().comparison().unwrap();
        let KernelTermNode::Match(matched) = left.node() else {
            panic!("the proof rewrite keeps the written match");
        };
        assert!(matches!(
            matched.arguments[0].node(),
            KernelTermNode::Constructor(_)
        ));
        assert_eq!(matched.arms[0].bindings, std::slice::from_ref(&binding));
        assert_eq!(matched.arguments[1], binding);
        assert_eq!(
            right.written_literal_bits(),
            Some((MachineIntegerType::UInt32, 7))
        );

        let replacement = KernelTerm::variable(ty, Variable(996_033));
        let mut exact = TermRewrite::new(&from, &to);
        exact.bitvector = Some((&original, &replacement));
        let result = exact.rewrite_written_field(&comparison);
        assert_eq!(
            result.producer_view().comparison().unwrap().2[0].variable(),
            Some(&Variable(996_033))
        );
        assert!(!original.has_cached_machine_leaf());
        assert!(!left.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
    }

    #[test]
    fn int32_match_computation_uses_the_selected_arm_without_exporting_the_match() {
        let _session = VerificationSession::enter();
        use crate::kernel::test_terms::int32_literal as word;
        let ty = KernelType::Program(ProgramType::Int32);
        let binding = KernelTerm::variable(ty.clone(), Variable(7));
        let field = KernelTerm::variable(ty.clone(), Variable(8));
        let symbol =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        let known = KernelConstructor::fixture(
            symbol.algebraic_type.clone(),
            "Arm".into(),
            vec![field.clone()],
        )
        .into_term();
        let unknown = KernelTermImport::default().algebraic(&symbol);
        for (scrutinee, expected) in [(known, Some(field)), (unknown, None)] {
            let matched = KernelMatch::test_arm(
                scrutinee,
                vec![binding.clone()],
                BindingNames::written(&["payload".into()]),
                binding.clone(),
            )
            .into_term();
            let other = word(9);
            let exports = KernelTermExport::machine_export_count();
            let reduced = crate::kernel::proof::fact_reasoning::reduce_known_int32_match_comparison(
                CompareRelation::LessThan,
                [&matched, &other].map(MachineOperandView::Shared),
            );

            assert_eq!(KernelTermExport::machine_export_count(), exports);
            let actual = reduced.as_ref().map(|condition| {
                let KernelTermNode::BoolCompare { arguments, .. } =
                    condition.root().unwrap().node()
                else {
                    panic!("comparison");
                };
                assert_eq!(arguments[1], other);
                arguments[0].clone()
            });
            assert_eq!(actual, expected);

            let value = ExecutionValue::Shared(matched.clone());
            for term in [
                Term::Bitvector32(StoredMachineTerm::from_value(value.clone()).unwrap()),
                Term::ProgramValue(value.into()),
            ] {
                let exports = KernelTermExport::machine_export_count();
                let mut rewrite = TermRewrite::empty();
                let output = rewrite.term(&term);
                assert_eq!(rewrite.refusal(), None);
                let root = match &output {
                    Term::Bitvector32(value) => value.root(),
                    Term::ProgramValue(value) => value.root(),
                    _ => panic!("machine result"),
                };
                assert_eq!(root, Some(expected.as_ref().unwrap_or(&matched)));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn retained_algebraic_children_keep_exact_replacement_and_iota_opacity() {
        let leaf = KernelMatch::test_scrutinee(vec![]);
        let native = AlgebraicTerm {
            algebraic_type: leaf.algebraic_type.clone(),
            node: AlgebraicTermNode::Match {
                scrutinee: Box::new(leaf.clone()),
                arms: vec![AlgebraicResultMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                    body: leaf.clone(),
                }],
            },
        };
        let inner = KernelMatch::import_algebraic(&mut KernelTermImport::default(), &native)
            .unwrap()
            .into_term();
        let outer = KernelMatch::fixture(
            KernelType::Algebraic(leaf.algebraic_type.clone()),
            inner.clone(),
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                },
                inner,
            )],
        )
        .unwrap();
        let mut replacement = leaf;
        replacement.node = AlgebraicTermNode::Variable(Variable(991997));
        let exports = KernelTermExport::algebraic_export_count();
        let mut rewrite = TermRewrite::new(&native, &replacement);
        assert_eq!(rewrite.reduce_retained_match(&outer).unwrap(), None);
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        let result = rewrite.retained_match(&outer).unwrap();
        for child in &result.arguments {
            assert_eq!(
                child.ty(),
                &KernelType::Algebraic(replacement.algebraic_type.clone())
            );
            assert!(matches!(
                child.node(),
                KernelTermNode::Variable(variable) if *variable == Variable(991997)
            ));
            assert_eq!(
                KernelTermExport::default().argument(child),
                Ok(PureFunctionArgument::algebraic(replacement.clone()))
            );
        }
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
    }

    #[test]
    fn common_numeric_match_reduction_agrees_with_native_checked_fields() {
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt64,
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
        ] {
            let ty = format.program_type();
            let binding = machine_variable(format, Variable(7));
            let payload = machine_variable(format, Variable(8));
            let datatype = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty)]);
            let common = single_arm(
                constructor(&datatype, vec![payload.clone()]),
                vec![binding.clone()],
                Default::default(),
                binding,
            );
            let result = TermRewrite::empty()
                .reduce_retained_match(&common)
                .unwrap()
                .unwrap();
            assert_eq!(result, payload);
        }
        let mut scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]);
        scrutinee.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(8)))],
        };
        let native = IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee),
            arms: vec![AlgebraicIntegerMatchArm {
                variant: "Arm".into(),
                bindings: vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(7)))],
                binding_names: Default::default(),
                body: IntegerTerm::Variable(Variable(7)).into(),
            }],
        };
        let common =
            KernelMatch::import_integer(&mut KernelTermImport::default(), &native).unwrap();
        let result = TermRewrite::empty()
            .reduce_retained_match(&common)
            .unwrap()
            .unwrap();
        assert_eq!(
            KernelTermExport::default()
                .integer(&result)
                .unwrap()
                .as_ref(),
            &IntegerTerm::Variable(Variable(8))
        );
    }

    #[test]
    fn nested_scalar_match_rewrite_keeps_unknown_arms_and_selects_the_bound_field() {
        let _session = crate::kernel::VerificationSession::enter();
        for ty in [
            ProgramType::Bool,
            ProgramType::Float32,
            ProgramType::Float64,
        ] {
            let variable = |id| KernelTerm::variable(KernelType::Program(ty), Variable(id));
            let symbolic = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty)]);
            let mut known = symbolic.clone();
            let field = if ty == ProgramType::Bool {
                ProgramValue::Bool(crate::kernel::RetainedBool::byte_variable(Variable(8)))
            } else {
                KernelFloatType::from_program_type(ty)
                    .unwrap()
                    .retain(variable(8))
            };
            known.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![AlgebraicValue::Program(field)],
            };
            let mut import = crate::kernel::KernelTermImport::for_exact_field_inputs();
            let symbolic = import.algebraic(&symbolic);
            let known = import.algebraic(&known);
            let arm = |scrutinee, body| {
                KernelMatch::test_arm(scrutinee, vec![variable(7)], Default::default(), body)
            };
            let unknown = arm(symbolic.clone(), variable(7)).into_term();
            for (inner, expected) in [
                (arm(known, variable(7)).into_term(), variable(8)),
                (unknown.clone(), unknown),
            ] {
                let input = arm(symbolic.clone(), inner);
                let expected = arm(symbolic.clone(), expected).into_term();
                let before = KernelMatch::scalar_output_count();
                let exports = KernelTermExport::machine_export_count();
                let rewritten = TermRewrite::empty().retained_match(&input).unwrap();
                assert_eq!(rewritten.into_term(), expected, "{ty:?}");
                assert_eq!(KernelMatch::scalar_output_count(), before);
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn common_match_rewrite_preserves_integer_capture_and_machine_scopes() {
        let native = IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Integer,
            ])),
            arms: vec![AlgebraicIntegerMatchArm {
                variant: "Arm".into(),
                binding_names: Default::default(),
                bindings: vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(2)))],
                body: IntegerTerm::Add(
                    IntegerTerm::Variable(Variable(1)).into(),
                    IntegerTerm::Variable(Variable(2)).into(),
                )
                .into(),
            }],
        };
        let common =
            KernelMatch::import_integer(&mut KernelTermImport::default(), &native).unwrap();
        let replacement = IntegerTerm::Variable(Variable(2));
        let renamings = BTreeMap::new();
        let mut old =
            TermRewrite::for_integer_variables(Variable(1), &replacement, false, &renamings);
        let expected = old.integer(&native);
        assert_eq!(old.refusal(), None);
        let mut new =
            TermRewrite::for_integer_variables(Variable(1), &replacement, false, &renamings);
        let actual = new.retained_match(&common).unwrap();
        assert_eq!(
            actual
                .export_integer(&mut KernelTermExport::default())
                .unwrap(),
            expected
        );
        assert!(new.scope.integer.is_empty());
        assert!(!new.integer_shadowed);

        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
        ] {
            let word = |id| crate::kernel::test_terms::machine_variable(format, Variable(id));
            let sum = |left, right| {
                KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [left, right])
            };
            let matched = program_match(word(2), sum(word(1), word(2)));
            // The replacement mentions the binder. Rename it even when
            // shadowing prevents the substitution from entering the body.
            for (target, left) in [(1, 2), (2, 1)] {
                let source = word(target);
                let replacement = word(2);
                let mut rewrite = TermRewrite::for_bits(&source, &replacement);
                let exports = KernelTermExport::machine_export_count();
                let actual = rewrite.retained_match(&matched).unwrap();
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                let binding = &actual.arms[0].bindings[0];
                let KernelTermNode::Variable(fresh) = binding.node() else {
                    panic!("expected a fresh machine variable");
                };
                assert_ne!(*fresh, Variable(1));
                assert_ne!(*fresh, Variable(2));
                assert_eq!(
                    actual,
                    program_match(word(fresh.0), sum(word(left), word(fresh.0)))
                );
                assert!(rewrite.scope.program_values.is_empty());
            }
        }
    }

    fn program_match(binding: KernelTerm, body: KernelTerm) -> KernelMatch {
        let KernelType::Program(ty) = binding.ty() else {
            panic!("expected a program binding");
        };
        let scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(*ty)]);
        KernelMatch::test_arm(
            KernelTermImport::default().algebraic(&scrutinee),
            vec![binding],
            Default::default(),
            body,
        )
    }

    #[test]
    fn common_match_pointer_transport_preserves_states_and_avoids_capture() {
        use crate::kernel::test_terms::{int32_add, int32_read};
        let _session = VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new());
        let source = Variable(3);
        let bound = Variable(2);
        let read = |variable| int32_read(ProgramPoint::at(&memory), Address::symbolic(variable));
        let binding = KernelTermImport::default().match_field(&AlgebraicValue::Program(
            ProgramValue::typed_pointer(Address::symbolic(bound), ProgramType::Int32.ptr()),
        ));
        let matched = program_match(binding, int32_add(read(source), read(bound)));
        let replacement = Address::symbolic(bound);
        let mut rewrite = TermRewrite::for_pointer_variable(source, &replacement);
        let actual = rewrite.retained_match(&matched).unwrap();
        let binding = &actual.arms[0].bindings[0];
        let pointer = binding.pointer_payload().unwrap().written_view().unwrap();
        let AddressBase::Symbolic(fresh) = pointer.address().base else {
            panic!("expected a symbolic pointer binding");
        };
        assert_ne!(fresh, source);
        assert_ne!(fresh, bound);
        // A newly allocated pointer can have the same value and a different
        // producer. Check the binder as a pointer and the reads as exact roots.
        assert_eq!(
            ProgramValue::Pointer(pointer.clone()),
            ProgramValue::typed_pointer(Address::symbolic(fresh), ProgramType::Int32.ptr())
        );
        assert_eq!(
            actual,
            program_match(binding.clone(), int32_add(read(bound), read(fresh)))
        );
        assert!(rewrite.scope.program_values.is_empty());
    }

    #[test]
    fn retained_algebraic_match_keeps_rewritten_pointer_evidence() {
        use crate::kernel::effective_type::{CAccessClass, CStructClass};
        let class = CAccessClass::Struct(CStructClass::opaque("RetainedPointer"));
        let original = ProgramValue::typed_pointer(
            Address::symbolic(Variable(991940)),
            ProgramType::Int32.ptr(),
        );
        let replacement = original
            .clone()
            .with_pointer_object_class(Some(class.clone()));
        assert_eq!(
            original, replacement,
            "value equality intentionally omits pointer evidence"
        );
        let key = AlgebraicValueType::application("PointerBox".into(), vec![]);
        let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
            name: "Box".into(),
            fields: vec![AlgebraicValueType::Program(ProgramType::Int32.ptr())],
        }]
        .into();
        let ty = AlgebraicType::test_definition(key, variants);
        let native = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Match {
                scrutinee: Box::new(KernelMatch::test_scrutinee(vec![])),
                arms: vec![AlgebraicResultMatchArm {
                    variant: "Arm".into(),
                    binding_names: Default::default(),
                    bindings: vec![],
                    body: AlgebraicTerm {
                        algebraic_type: ty,
                        node: AlgebraicTermNode::Constructor {
                            variant: "Box".into(),
                            fields: vec![AlgebraicValue::Program(original.clone())],
                        },
                    },
                }],
            },
        };
        let common =
            KernelMatch::import_algebraic(&mut KernelTermImport::default(), &native).unwrap();
        let (ProgramValue::Pointer(from), ProgramValue::Pointer(to)) = (&original, &replacement)
        else {
            unreachable!()
        };
        let mut rewrite = TermRewrite::for_pointer_value_exact(from, to);
        let result = rewrite.retained_match(&common).unwrap().into_term();
        let result = KernelTermExport::default().algebraic(&result).unwrap();
        let AlgebraicTermNode::Match { arms, .. } = result.node else {
            unreachable!()
        };
        let AlgebraicTermNode::Constructor { fields, .. } = &arms[0].body.node else {
            unreachable!()
        };
        let AlgebraicValue::Program(ProgramValue::Pointer(pointer)) = &fields[0] else {
            unreachable!()
        };
        assert!(pointer.supports_object_class(&class));
    }

    #[test]
    fn common_match_refuses_a_composite_source_under_a_program_binder_and_restores_scope() {
        use crate::kernel::test_terms::{int32_add, int32_literal, int32_variable};
        let source = int32_add(int32_variable(1), int32_variable(2));
        let matched = program_match(int32_variable(2), source.clone());
        let replacement = int32_literal(7);
        let mut rewrite = TermRewrite::for_bits(&source, &replacement);
        assert_eq!(
            rewrite.retained_match(&matched),
            Err(RewriteRefusal::UnsupportedScope)
        );
        assert!(rewrite.scope.program_values.is_empty());
    }

    #[test]
    fn written_match_key_checks_retained_payload_and_binders() {
        let _session = crate::kernel::VerificationSession::enter();

        let binder = Variable(996_026);
        let payload = Variable(996_027);
        for carrier in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
            let datatype = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(
                carrier.program_type(),
            )]);
            let build = |binder, payload| {
                single_arm(
                    constructor(&datatype, vec![machine_variable(carrier, payload)]),
                    vec![machine_variable(carrier, binder)],
                    Default::default(),
                    crate::kernel::test_terms::int32_literal(6),
                )
                .into_term()
            };
            let retained = build(binder, payload);
            let same = build(binder, payload);
            let changed_binding = build(Variable(996_028), payload);
            let changed_payload = build(binder, Variable(996_029));
            let outputs = || {
                (
                    KernelTermExport::algebraic_export_count(),
                    KernelTermExport::machine_export_count(),
                    KernelMatch::scalar_output_count(),
                )
            };
            let before = outputs();
            let key = retained.scalar_storage_key();
            assert!(key == same.scalar_storage_key());
            assert!(key != changed_binding.scalar_storage_key());
            assert!(key != changed_payload.scalar_storage_key());
            assert_eq!(outputs(), before);
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/term_rewrite/retained_matches.rs");
}
