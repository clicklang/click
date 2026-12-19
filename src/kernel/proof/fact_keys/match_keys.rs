//! Scoped alpha identities for selected native match leaves. Common parents
//! keep their DAG; only the existing match payload is visited here.
use super::*;
use crate::kernel::proof::term_rewrite::{BindingCarrier, binding_variable};
use crate::kernel::{AlgebraicValue, AlgebraicValueType, KernelTerm, KernelType};

/// One arm of a match key: its binders are renumbered in a fresh scope, so
/// arms that differ only in the variables they bind have equal keys. The body
/// is a machine, algebraic or Integer key according to the match's result.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(super) struct Arm<Body> {
    variant: String,
    types: Vec<crate::kernel::AlgebraicValueType>,
    body: Body,
}

/// The traversal already resolved body occurrences under this arm's
/// declarations. Only their types and positions enter the finished key.
pub(super) fn retained_arm<T>(arm: &crate::kernel::KernelMatchArm, body: T) -> Option<Arm<T>> {
    let types = arm
        .bindings
        .iter()
        .map(|binding| Some(retained_declaration(binding)?.2))
        .collect::<Option<_>>()?;
    Some(Arm {
        variant: arm.variant.clone(),
        types,
        body,
    })
}

/// The key of an algebraic-valued match: its scrutinee in the outer scope and
/// each arm's body under that arm's binders.
pub(super) fn algebraic<const ALLOW_LOADS: bool>(
    scrutinee: &AlgebraicTerm,
    arms: &[crate::kernel::AlgebraicResultMatchArm],
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<(AlphaAlgebraicKey, Vec<Arm<Canonical<AlphaAlgebraicKey>>>)> {
    let scrutinee =
        alpha_algebraic_key_with_bindings::<ALLOW_LOADS>(scrutinee, bindings, next_binder)?;
    let arms = scoped_arms(
        arms.iter()
            .map(|arm| (arm.variant.as_str(), arm.bindings.as_slice(), &arm.body)),
        written_declaration,
        |body, bindings, next_binder| {
            alpha_algebraic_key_with_bindings::<ALLOW_LOADS>(body, bindings, next_binder)
                .map(Canonical::new)
        },
        bindings,
        next_binder,
    )?;
    Some((scrutinee, arms))
}

pub(super) fn written_declaration(
    value: &AlgebraicValue,
) -> Option<(BindingCarrier, Variable, AlgebraicValueType)> {
    let (carrier, variable) = binding_variable(value)?;
    Some((carrier, variable, value.value_type()))
}

/// A declaration has a typed identity even when its occurrence is observed
/// at a different machine format. Keep the declared field type in the key.
pub(super) fn retained_declaration(
    binding: &KernelTerm,
) -> Option<(BindingCarrier, Variable, AlgebraicValueType)> {
    use crate::kernel::primitives::structure::{carrier, declaration};
    let (name, ty) = declaration(binding)?;
    let kind = match binding.ty() {
        KernelType::Integer => AlgebraicValueType::Integer,
        KernelType::Bool => AlgebraicValueType::Program(ProgramType::Bool),
        KernelType::Program(domain) => AlgebraicValueType::Program(*domain),
        KernelType::Algebraic(ty) => ty.value_type(),
        _ => return None,
    };
    Some((carrier(&ty), name, kind))
}

/// Keys each arm under its own binders: every binder gets the next ordinal in
/// a fresh Integer and machine scope, the body is keyed, and the outer
/// bindings, scopes and ordinal are restored, so sibling arms reuse ordinals.
pub(super) fn scoped_arms<'a, Declaration: 'a, Body, Key>(
    arms: impl ExactSizeIterator<Item = (&'a str, &'a [Declaration], Body)>,
    mut read_declaration: impl FnMut(
        &Declaration,
    ) -> Option<(BindingCarrier, Variable, AlgebraicValueType)>,
    mut key_body: impl FnMut(Body, &mut AlphaBindings, &mut usize) -> Option<Key>,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<Vec<Arm<Key>>> {
    let mut keys = Vec::with_capacity(arms.len());
    for (variant, declarations, body) in arms {
        alpha_work_checkpoint(bindings, 1)?;
        let mut types = Vec::with_capacity(declarations.len());
        let mut names = Vec::with_capacity(declarations.len());
        for binding in declarations {
            alpha_work_checkpoint(bindings, 1)?;
            let (carrier, name, ty) = read_declaration(binding)?;
            names.push((carrier, name));
            types.push(ty);
        }
        let result = bindings.scoped(next_binder, names, |env, next| {
            Some(Arm {
                variant: variant.into(),
                types,
                body: key_body(body, env, next)?,
            })
        });
        keys.push(result?);
    }
    Some(keys)
}

#[cfg(test)]
pub(crate) fn retained_alpha_equivalent(
    left: &crate::kernel::KernelMatch,
    right: &crate::kernel::KernelMatch,
) -> Option<bool> {
    if left.result_type != right.result_type {
        return Some(false);
    }
    fn key(matched: &crate::kernel::KernelMatch) -> Option<(AlphaBitvectorKey, usize)> {
        let crate::kernel::KernelType::Program(ty) = matched.result_type else {
            return None;
        };
        crate::kernel::MachineIntegerType::from_program_type(ty)?;
        let mut bindings = fold_keys::bindings();
        let key =
            typed::machine_match::<false>(&matched.clone().into_term(), &mut bindings, &mut 0)?;
        Some((key, bindings.work_units))
    }
    let (left, lw) = key(left)?;
    let (right, rw) = key(right)?;
    if crate::instrumentation::deadline_exceeded_with_work(lw.saturating_add(rw)) {
        return None;
    }
    Some(left == right)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms::{click_call, machine_variable};
    use crate::kernel::{AlgebraicValue, KernelMatch, KernelMatchArm, KernelTermImport};

    /// The `format` match over `Payload` v900 whose arms `Arm{i}` each bind
    /// `bound` at `format` and return the given bodies.
    fn match_with_bodies(
        format: MachineIntegerType,
        bound: u64,
        bodies: Vec<KernelTerm>,
    ) -> KernelMatch {
        let mut import = KernelTermImport::default();
        let scrutinee = import.algebraic(&payload(900));
        let arms = bodies
            .into_iter()
            .enumerate()
            .map(|(index, body)| {
                KernelMatchArm::import(
                    &mut import,
                    &format!("Arm{index}"),
                    &[AlgebraicValue::Program(
                        format.symbolic_value(Variable(bound)),
                    )],
                    body,
                    &Default::default(),
                )
            })
            .collect();
        KernelMatch::fixture(KernelType::Program(format.program_type()), scrutinee, arms).unwrap()
    }

    /// `count` arms, each returning its binder `bound`.
    fn selected_match(format: MachineIntegerType, bound: u64, count: usize) -> KernelMatch {
        let bodies = (0..count)
            .map(|_| machine_variable(format, Variable(bound)))
            .collect();
        match_with_bodies(format, bound, bodies)
    }

    fn key(term: &KernelMatch) -> Option<AlphaBitvectorKey> {
        typed::machine_match::<false>(
            &term.clone().into_term(),
            &mut fold_keys::bindings(),
            &mut 0,
        )
    }

    #[test]
    fn comparison_keys_keep_the_selected_match_and_its_free_operand() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let selected = selected_match(format, 100, 2).into_term();
            let variable = machine_variable(format, Variable(101));
            let source = crate::kernel::test_terms::root_condition::written_comparison(
                format,
                CompareRelation::LessThan,
                [&selected, &variable],
            );
            let root = source.root().cloned().unwrap();
            let expected = MemoryErasedConditionKey::Comparison(
                BitvectorComparisonOp::Compare(format, CompareRelation::LessThan),
                memory_operands::operand(crate::kernel::test_terms::view(&selected)),
                memory_operands::operand(crate::kernel::test_terms::view(&variable)),
            );
            assert_stored_proposition_keys(&root, &expected);
        }
    }

    #[test]
    fn match_alpha_keys_preserve_free_variables_and_arm_scope() {
        let int32 = MachineIntegerType::Int32;
        let left = selected_match(int32, 100, 2);
        let right = selected_match(int32, 200, 2);
        assert!(key(&left).is_some());
        assert_eq!(key(&left), key(&right));
        let different = match_with_bodies(
            int32,
            200,
            vec![
                machine_variable(int32, Variable(200)),
                machine_variable(int32, Variable(100)),
            ],
        );
        assert_ne!(key(&left), key(&different));

        // A C binder must not capture an algebraic argument with the same ID.
        let with_free_algebraic = |bound| {
            let body = click_call(
                "read",
                vec![PureFunctionArgument::algebraic(AlgebraicTerm {
                    algebraic_type: crate::kernel::AlgebraicType::parameter("Other".into()),
                    node: AlgebraicTermNode::Variable(Variable(bound)),
                })],
                crate::kernel::DeclaredResultType::int32(),
            );
            match_with_bodies(int32, bound, vec![body])
        };
        assert_ne!(
            key(&with_free_algebraic(100)),
            key(&with_free_algebraic(200))
        );
    }

    #[test]
    fn annotated_pointer_fields_bind_names_without_erasing_their_evidence() {
        use crate::kernel::effective_type::{CAccessClass, CStructClass};
        use crate::kernel::primitives::structure::{
            declaration, plain_pointer_name, renamed_declaration,
        };
        use crate::kernel::{Address, Pointer};
        let _session = crate::kernel::VerificationSession::enter();
        let ty = ProgramType::Int32Pointer;
        let class = CAccessClass::Struct(CStructClass::opaque("Node"));
        let pointer =
            |name| Pointer::new(Address::symbolic(name), ty).with_object_class(Some(class.clone()));
        let build = |name| {
            let scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty)]);
            KernelMatch::test_arm(
                KernelTermImport::default().algebraic(&scrutinee),
                vec![KernelTerm::shared_pointer_value(
                    pointer(name).into_shared(),
                )],
                Default::default(),
                KernelTerm::int32_literal(1),
            )
        };
        let [x, y] = [Variable(911), Variable(912)];
        let a = build(x);
        let binding = &a.arms[0].bindings[0];
        assert_eq!(declaration(binding), Some((x, KernelType::Program(ty))));
        assert_eq!(plain_pointer_name(binding.pointer_payload().unwrap()), None);
        assert_eq!(retained_alpha_equivalent(&a, &build(y)), Some(true));
        let fresh = renamed_declaration(binding, y).unwrap();
        assert_eq!(declaration(&fresh), Some((y, KernelType::Program(ty))));
        let renamed = fresh.pointer_payload().unwrap().written_view().unwrap();
        assert_eq!(renamed.object_class(), Some(class.clone()));
        assert!(renamed.supports_object_class(&class));
        let moved = pointer(x).with_address(Address::symbolic(x).offset_by_bytes(4));
        assert!(declaration(&KernelTerm::shared_pointer_value(moved.into_shared())).is_none());
    }

    #[test]
    fn boolean_field_declarations_keep_their_carrier_and_word_conversion() {
        use crate::kernel::primitives::structure::renamed_declaration;
        use crate::kernel::test_terms::{int32_literal, int32_var};
        use crate::kernel::{CompareRelation, MachineOperandView, StoredConditionTerm};
        let _session = crate::kernel::VerificationSession::enter();
        for word in [false, true] {
            let build = |name| {
                let guard = if word {
                    StoredConditionTerm::machine_compare(
                        MachineIntegerType::Int32,
                        CompareRelation::Equal,
                        [&int32_var(name), &int32_literal(0)].map(MachineOperandView::Shared),
                    )
                    .negated()
                } else {
                    StoredConditionTerm::variable(name)
                };
                let root = guard.kernel_operand();
                let body = KernelTerm::machine_if_shared(
                    MachineIntegerType::Int32,
                    [root.clone(), int32_literal(2), int32_literal(3)],
                );
                let mut import = KernelTermImport::default();
                KernelMatch::test_arm(
                    import.algebraic(&payload(909)),
                    vec![root],
                    Default::default(),
                    body,
                )
            };
            let [a, b] = [Variable(111), Variable(222)].map(build);
            let binding = &a.arms[0].bindings[0];
            assert_eq!(
                retained_declaration(binding),
                Some((
                    BindingCarrier::Program,
                    Variable(111),
                    AlgebraicValueType::Program(ProgramType::Bool),
                ))
            );
            assert_eq!(
                renamed_declaration(binding, Variable(222)).unwrap(),
                b.arms[0].bindings[0]
            );
            assert_eq!(retained_alpha_equivalent(&a, &b), Some(true));
        }
    }

    #[test]
    fn common_match_alpha_keys_agree_with_native_scopes() {
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
        ] {
            let left = selected_match(format, 100, 2);
            let changed = match_with_bodies(
                format,
                200,
                vec![
                    machine_variable(format, Variable(200)),
                    machine_variable(format, Variable(100)),
                ],
            );
            for (right, expected) in [(selected_match(format, 200, 2), true), (changed, false)] {
                assert_eq!(key(&left).unwrap() == key(&right).unwrap(), expected);
                assert_eq!(retained_alpha_equivalent(&left, &right), Some(expected));
            }
        }
    }

    fn payload(variable: u64) -> AlgebraicTerm {
        AlgebraicTerm {
            algebraic_type: crate::kernel::AlgebraicType::parameter("Payload".into()),
            node: AlgebraicTermNode::Variable(Variable(variable)),
        }
    }

    /// `depth` nested matches of `arms` arms each; every arm binds
    /// `base + level`, the first arm holds the next level, and every other
    /// body returns its binder.
    fn algebraic_match(base: u64, arms: usize, depth: usize) -> AlgebraicTerm {
        fn level(base: u64, arms: usize, depth: usize, at: usize) -> AlgebraicTerm {
            let scrutinee = if at == 0 {
                payload(900)
            } else {
                payload(base + at as u64 - 1)
            };
            let bound = base + at as u64;
            AlgebraicTerm {
                algebraic_type: scrutinee.algebraic_type.clone(),
                node: AlgebraicTermNode::Match {
                    scrutinee: Box::new(scrutinee),
                    arms: (0..arms)
                        .map(|index| crate::kernel::AlgebraicResultMatchArm {
                            variant: format!("Arm{index}"),
                            bindings: vec![AlgebraicValue::Algebraic(payload(bound))],
                            body: if index > 0 || at + 1 == depth {
                                payload(bound)
                            } else {
                                level(base, arms, depth, at + 1)
                            },
                            binding_names: Default::default(),
                        })
                        .collect(),
                },
            }
        }
        level(base, arms, depth, 0)
    }

    fn algebraic_key(term: &AlgebraicTerm) -> Option<AlphaAlgebraicKey> {
        alpha_algebraic_key_with_bindings::<false>(term, &mut fold_keys::bindings(), &mut 0)
    }

    fn integer_match(bound: u64, count: usize) -> IntegerTerm {
        IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(payload(900)),
            arms: (0..count)
                .map(|index| crate::kernel::AlgebraicIntegerMatchArm {
                    variant: format!("Arm{index}"),
                    bindings: vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(
                        bound,
                    )))],
                    body: IntegerTerm::Variable(Variable(bound)).into(),
                    binding_names: Default::default(),
                })
                .collect(),
        }
    }

    #[test]
    fn algebraic_match_alpha_keys_rename_arm_binders_and_keep_free_variables() {
        let _session = crate::kernel::VerificationSession::enter();
        let left = algebraic_match(100, 2, 2);
        assert!(algebraic_key(&left).is_some());
        assert_eq!(
            algebraic_key(&left),
            algebraic_key(&algebraic_match(200, 2, 2))
        );
        // An arm body naming an outer free variable is not its own binder.
        let mut free = algebraic_match(200, 2, 1);
        let AlgebraicTermNode::Match { arms, .. } = &mut free.node else {
            unreachable!()
        };
        arms[1].body = payload(100);
        assert_ne!(
            algebraic_key(&algebraic_match(100, 2, 1)),
            algebraic_key(&free)
        );
        // The scrutinee's free variable stays exact.
        let mut other = algebraic_match(100, 2, 1);
        let AlgebraicTermNode::Match { scrutinee, .. } = &mut other.node else {
            unreachable!()
        };
        **scrutinee = payload(901);
        assert_ne!(
            algebraic_key(&algebraic_match(100, 2, 1)),
            algebraic_key(&other)
        );
    }

    #[test]
    fn integer_match_alpha_keys_rename_arm_binders_and_keep_free_variables() {
        let _session = crate::kernel::VerificationSession::enter();
        let key = |term: &IntegerTerm| alpha_integer_key(term, &mut BTreeMap::new());
        let left = integer_match(100, 2);
        assert!(key(&left).is_some());
        assert_eq!(key(&left), key(&integer_match(200, 2)));
        let mut free = integer_match(200, 2);
        let IntegerTerm::AlgebraicMatch { arms, .. } = &mut free else {
            unreachable!()
        };
        arms[1].body = IntegerTerm::Variable(Variable(100)).into();
        assert_ne!(key(&left), key(&free));
    }

    mod scaling_tests {
        include!("../../../scaling_tests/kernel/proof/fact_keys/match_keys.rs");
    }
}
