//! Match spelling uses the same scoped names as nested folds. Only arm bodies
//! see their declarations; scrutinees are raised in the enclosing scope.
use super::*;
use crate::kernel::proof::term_rewrite::{BindingCarrier, typed_declaration_variable};
use crate::kernel::{KernelMatch, KernelTerm, KernelType};

pub(super) fn raise_match(
    matched: &KernelMatch,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    folds::scope(|| {
        let KernelType::Algebraic(ty) = matched.arguments[0].ty() else {
            return None;
        };
        let scrutinee = raise_kernel_term(
            &matched.arguments[0],
            parameter_binding,
            state,
            bound_variables,
        )?;
        let arms = raise_arms(
            &ty.name,
            matched
                .arms
                .iter()
                .zip(&matched.arguments[1..])
                .map(|(arm, body)| {
                    (
                        arm.variant.as_str(),
                        &arm.binding_names,
                        arm.bindings.as_slice(),
                        body,
                    )
                }),
            shared_declaration_variable,
            shared_declaration_slice,
            |body| raise_kernel_term(body, parameter_binding, state, bound_variables),
            |name| written_binder_name_is_free(name, parameter_binding, state, bound_variables),
        )?;
        Some(SyntaxTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee),
            arms,
        })
    })
}

// Declarations name a single typed variable. Read that declaration directly;
// neither arm bodies nor pointer producer metadata participate in its name.
fn shared_declaration_variable(term: &KernelTerm) -> Option<(BindingCarrier, Variable)> {
    use crate::kernel::{KernelAddressOffset, KernelMachineLiteral, KernelTermNode as N};
    crate::instrumentation::record_deterministic_work(1);
    let term = match term.node() {
        N::ProgramParameter { operand } => operand,
        // An observed pointer binder keeps the pointer it observes: the
        // binder variable is read from that retained producer.
        N::ObservedPointer(observed) => return shared_declaration_variable(observed.source()),
        _ => term,
    };
    if let N::Variable(variable) = term.node() {
        let carrier = match term.ty() {
            KernelType::Integer => BindingCarrier::Integer,
            KernelType::Algebraic(_) => BindingCarrier::Algebraic,
            KernelType::Bool => BindingCarrier::Program,
            KernelType::Program(
                ProgramType::Bool
                | ProgramType::Int8
                | ProgramType::UInt8
                | ProgramType::Int16
                | ProgramType::UInt16
                | ProgramType::Int32
                | ProgramType::UInt32
                | ProgramType::Int64
                | ProgramType::UInt64
                | ProgramType::Int128
                | ProgramType::UInt128
                | ProgramType::Float32
                | ProgramType::Float64,
            ) => BindingCarrier::Program,
            _ => return None,
        };
        return Some((carrier, *variable));
    }
    let variable = match term.node() {
        N::Pointer(value)
        | N::PointerRead { value, .. }
        | N::PointerArithmetic { value, .. }
        | N::PointerCall { value, .. } => {
            let address = &value.node().address;
            if !matches!(address.offset().node(), KernelAddressOffset::Constant(0)) {
                return None;
            }
            match address.atom() {
                AddressBase::Symbolic(variable) | AddressBase::FunctionSymbolic(variable) => {
                    *variable
                }
                _ => return None,
            }
        }
        // C's Boolean binder is the written conversion of one fresh word.
        N::BoolIf { arguments }
            if matches!(arguments[1].node(), N::BoolLiteral(false))
                && matches!(arguments[2].node(), N::BoolLiteral(true)) =>
        {
            let N::BoolCompare {
                format: MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                relation: CompareRelation::Equal,
                arguments,
            } = arguments[0].node()
            else {
                return None;
            };
            if !matches!(
                arguments[1].node(),
                N::MachineLiteral(KernelMachineLiteral::Word32(0))
            ) {
                return None;
            }
            let N::Variable(variable) = arguments[0].node() else {
                return None;
            };
            *variable
        }
        N::ImportedScalar(_) | N::NativeDescriptor(_) | N::ObservedArgument(_) => {
            let value = term.program_value_native_compat()?;
            crate::kernel::proof::term_rewrite::program_declaration_variable(value)?
        }
        _ => return None,
    };
    Some((BindingCarrier::Program, variable))
}

/// The element type of the slice a declaration names, when it names one: a
/// wide pointer binder.
fn shared_declaration_slice(term: &KernelTerm) -> Option<crate::kernel::SliceElement> {
    use crate::kernel::KernelTermNode as N;
    let term = match term.node() {
        N::ProgramParameter { operand } => operand,
        _ => term,
    };
    match term.node() {
        N::Pointer(value) | N::PointerRead { value, .. } | N::PointerCall { value, .. } => {
            value.len()?;
            slice_element_of(value.node().program_type)
        }
        _ => None,
    }
}

fn slice_element_of(program_type: ProgramType) -> Option<crate::kernel::SliceElement> {
    match program_type {
        ProgramType::SlicePointer(element) => Some(element),
        _ => None,
    }
}

struct ArmScope(Vec<folds::Binding>, Vec<folds::SliceBinding>);
impl Drop for ArmScope {
    fn drop(&mut self) {
        while self.1.pop().is_some() {}
        while self.0.pop().is_some() {}
    }
}

fn raise_arms<'a, T: 'a, D: 'a>(
    type_name: &str,
    inputs: impl ExactSizeIterator<Item = (&'a str, &'a crate::kernel::BindingNames, &'a [D], &'a T)>,
    declaration_variable: impl Fn(&D) -> Option<(BindingCarrier, Variable)>,
    declaration_slice: impl Fn(&D) -> Option<crate::kernel::SliceElement>,
    raise_body: impl Fn(&T) -> Option<SyntaxTerm>,
    name_is_free: impl Fn(&str) -> bool,
) -> Option<Vec<crate::surface::AlgebraicMatchArm>> {
    let mut arms = Vec::with_capacity(inputs.len());
    for (variant, binding_names, declarations, body) in inputs {
        let mut scopes = ArmScope(Vec::with_capacity(declarations.len()), Vec::new());
        let mut names = Vec::with_capacity(declarations.len());
        for (index, declaration) in declarations.iter().enumerate() {
            let (carrier, variable) = declaration_variable(declaration)?;
            let carrier = match carrier {
                BindingCarrier::Program => folds::BinderCarrier::Program,
                BindingCarrier::Integer => folds::BinderCarrier::Integer,
                BindingCarrier::Algebraic => folds::BinderCarrier::Algebraic,
            };
            let name = folds::written_or_fresh(binding_names.get(index), &name_is_free);
            scopes
                .0
                .push(folds::Binding::enter((carrier, variable), name.clone()));
            if let Some(element) = declaration_slice(declaration) {
                scopes.1.push(folds::SliceBinding::enter(variable, element));
            }
            names.push(name);
        }
        let body = raise_body(body)?;
        // Restore in reverse order, including repeated IDs in malformed inputs.
        drop(scopes);
        arms.push(crate::surface::AlgebraicMatchArm {
            type_name: type_name.to_string(),
            variant: variant.to_string(),
            bindings: names,
            body,
        });
    }
    Some(arms)
}

pub(super) fn raise_machine_match(
    term: &OldMachineTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let OldMachineTerm::AlgebraicMatch { scrutinee, arms } = term else {
        return None;
    };
    folds::scope(|| {
        let expression =
            synthesize_surface_algebraic(scrutinee, parameter_binding, state, bound_variables)?;
        let arms = raise_arms(
            &scrutinee.algebraic_type.name,
            arms.iter().map(|arm| {
                (
                    arm.variant.as_str(),
                    &arm.binding_names,
                    arm.bindings.as_slice(),
                    &arm.body,
                )
            }),
            typed_declaration_variable,
            |binding: &crate::kernel::AlgebraicValue| match binding {
                crate::kernel::AlgebraicValue::Program(ProgramValue::Pointer(pointer)) => {
                    slice_element_of(pointer.program_type())
                }
                _ => None,
            },
            |body| synthesize_surface_bitvector(body, parameter_binding, state, bound_variables),
            |name| written_binder_name_is_free(name, parameter_binding, state, bound_variables),
        )?;
        Some(SyntaxTerm::AlgebraicMatch {
            scrutinee: Box::new(expression),
            arms,
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{
        AlgebraicTerm, AlgebraicTermNode, AlgebraicType, AlgebraicValueType, BindingNames,
        IntegerTerm, KernelMatchArm, KernelTermImport, PureFunctionArgument,
    };

    #[test]
    fn shared_declarations_preserve_native_carriers_and_refusals() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(991951);
        let word = OldMachineTerm::var(variable);
        let carrier = |value: Option<(BindingCarrier, Variable)>| {
            value.map(|(kind, variable)| {
                (
                    match kind {
                        BindingCarrier::Program => 0,
                        BindingCarrier::Integer => 1,
                        BindingCarrier::Algebraic => 2,
                    },
                    variable,
                )
            })
        };
        let mut values = vec![
            crate::kernel::int32(word.clone()),
            crate::kernel::MachineIntegerType::Int128.symbolic_value(variable),
            crate::kernel::float32(word.clone()),
            ProgramValue::from_written_bool(word.clone()),
            ProgramValue::typed_pointer(Address::symbolic(variable), ProgramType::Int32Pointer),
            crate::kernel::test_terms::int32_literal_value(0),
        ];
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            for zero in [
                OldMachineTerm::constant(0),
                OldMachineTerm::uint32_constant(0),
            ] {
                values.push(ProgramValue::from_written_bool(
                    OldMachineTerm::bool_cast_stored(
                        MachineIntegerType::UInt8,
                        crate::kernel::StoredConditionTerm::written_machine_comparison(
                            format,
                            CompareRelation::Equal,
                            [
                                crate::kernel::MachineOperandView::Old(&word),
                                crate::kernel::MachineOperandView::Old(&zero),
                            ],
                        )
                        .negated(),
                    ),
                ));
            }
        }
        for width in [MachineIntegerType::UInt8, MachineIntegerType::UInt32] {
            values.push(ProgramValue::from_written_bool(
                OldMachineTerm::bool_cast_stored(
                    width,
                    crate::kernel::StoredConditionTerm::variable(variable),
                ),
            ));
        }
        for value in values {
            let native = crate::kernel::AlgebraicValue::Program(value.clone());
            let root = KernelTermImport::default().argument(&PureFunctionArgument::Value(value));
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            assert_eq!(
                carrier(shared_declaration_variable(&root)),
                carrier(typed_declaration_variable(&native)),
                "{root:?}"
            );
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
        }
    }

    /// Whether `body` is a reference to `binder`: a bitvector position
    /// spells it as a program variable, any other as `binder.reference()`.
    fn names_binder(body: &SyntaxTerm, binder: &SurfaceBinder) -> bool {
        *body == binder.reference()
            || *body
                == SyntaxTerm::ProgramExpression(ProgramExpression::Variable(binder.clone().into()))
    }
    #[test]
    fn common_match_surface_retains_each_result_carrier_and_typed_binding() {
        let variable = Variable(991950);
        let algebraic = AlgebraicTerm {
            algebraic_type: AlgebraicType::parameter("Payload".into()),
            node: AlgebraicTermNode::Variable(variable),
        };
        for (ty, value) in [
            (
                AlgebraicValueType::Program(ProgramType::Bool),
                PureFunctionArgument::Value(ProgramValue::from_written_bool(
                    OldMachineTerm::bool_cast_stored(
                        MachineIntegerType::UInt8,
                        crate::kernel::StoredConditionTerm::variable(variable),
                    ),
                )),
            ),
            (
                AlgebraicValueType::Algebraic {
                    name: "Payload".into(),
                    arguments: vec![],
                },
                PureFunctionArgument::Value(ProgramValue::Parameter(Box::new(algebraic.clone()))),
            ),
            (
                AlgebraicValueType::Program(ProgramType::Float32),
                PureFunctionArgument::Value(crate::kernel::float32(OldMachineTerm::var(variable))),
            ),
            (
                AlgebraicValueType::Program(ProgramType::Float64),
                PureFunctionArgument::Value(crate::kernel::float64(OldMachineTerm::var(variable))),
            ),
            (
                AlgebraicValueType::Program(ProgramType::Int32),
                PureFunctionArgument::Value(crate::kernel::int32(OldMachineTerm::var(variable))),
            ),
            (
                AlgebraicValueType::Program(ProgramType::UInt64),
                PureFunctionArgument::Value(ProgramValue::UInt64(
                    crate::kernel::RetainedUInt64::from_test_word(OldMachineTerm::var(variable)),
                )),
            ),
            (
                AlgebraicValueType::Program(ProgramType::UInt128),
                PureFunctionArgument::Value(
                    crate::kernel::MachineIntegerType::UInt128.symbolic_value(variable),
                ),
            ),
            (
                AlgebraicValueType::Integer,
                PureFunctionArgument::Integer(IntegerTerm::Variable(variable).into()),
            ),
            (
                AlgebraicValueType::Algebraic {
                    name: "Payload".into(),
                    arguments: vec![],
                },
                PureFunctionArgument::algebraic(algebraic),
            ),
        ] {
            let mut import = KernelTermImport::default();
            let scrutinee = KernelMatch::test_scrutinee(vec![ty]);
            let AlgebraicTermNode::Variable(scrutinee_id) = scrutinee.node else {
                panic!()
            };
            let scrutinee = import.argument(&PureFunctionArgument::algebraic(scrutinee));
            let declaration = import.argument(&value);
            let body = match &value {
                PureFunctionArgument::Value(ProgramValue::Parameter(value)) => {
                    import.argument(&PureFunctionArgument::algebraic((**value).clone()))
                }
                _ => declaration.clone(),
            };
            let matched = KernelMatch::new(
                if body.ty() == &KernelType::Bool {
                    KernelType::Program(ProgramType::Bool)
                } else {
                    body.ty().clone()
                },
                scrutinee,
                vec![(
                    KernelMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![declaration],
                        binding_names: BindingNames::written(&["item".into()]),
                    },
                    body,
                )],
            )
            .unwrap();
            let names = BTreeMap::from([(scrutinee_id, "payload".into())]);
            let result = raise_match(
                &matched,
                ParameterBinding::default(),
                &ExecutionState::new(),
                &names,
            )
            .unwrap();
            if let KernelType::Program(ty) = &matched.result_type {
                let value = ProgramValue::from_bitvector_term(
                    *ty,
                    matched.export_machine(&mut Default::default()).unwrap(),
                )
                .unwrap();
                let source = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(*ty)]);
                let state = ExecutionState::new()
                    .with_local("payload", ProgramValue::Parameter(Box::new(source)));
                let raised =
                    synthesize_surface_value(&value, ParameterBinding::default(), &state).unwrap();
                let SyntaxTerm::AlgebraicMatch { arms, .. } = raised else {
                    panic!("written match")
                };
                let [arm] = arms.as_slice() else {
                    panic!("one written arm")
                };
                assert_eq!(arm.type_name, "MatchScope");
                assert_eq!(arm.variant, "Arm");
                let [payload] = arm.bindings.as_slice() else {
                    panic!("one payload")
                };
                assert!(names_binder(&arm.body, payload));
            }
            let SyntaxTerm::AlgebraicMatch { scrutinee, arms } = result else {
                panic!()
            };
            assert_eq!(*scrutinee, SyntaxTerm::Binding("payload".into()));
            // The arm keeps the name written on it.
            assert!(matches!(
                arms[0].bindings.as_slice(),
                [SurfaceBinder::Written(name)] if name == "item"
            ));
            assert!(names_binder(&arms[0].body, &arms[0].bindings[0]));
            assert!(folds::scoped_binder_name(folds::BinderCarrier::Algebraic, variable).is_none());
            assert!(folds::binder_name(true, variable).is_none());
            assert!(folds::binder_name(false, variable).is_none());
        }
    }
    #[test]
    fn common_match_surface_separates_typed_ids_and_avoids_free_name_capture() {
        let mut import = KernelTermImport::default();
        let id = Variable(991960);
        let scrutinee = KernelMatch::test_scrutinee(vec![
            AlgebraicValueType::Program(ProgramType::Int32),
            AlgebraicValueType::Integer,
        ]);
        let AlgebraicTermNode::Variable(scrutinee_id) = scrutinee.node else {
            panic!()
        };
        let scrutinee = import.argument(&PureFunctionArgument::algebraic(scrutinee));
        let c = import.argument(&PureFunctionArgument::Value(crate::kernel::int32(
            OldMachineTerm::var(id),
        )));
        let integer = import.integer(&IntegerTerm::Variable(id).into());
        let body = IntegerTerm::Add(
            IntegerTerm::Add(
                IntegerTerm::Variable(id).into(),
                IntegerTerm::from_machine(MachineIntegerType::Int32, OldMachineTerm::var(id))
                    .unwrap()
                    .into(),
            )
            .into(),
            IntegerTerm::Variable(Variable(991961)).into(),
        );
        let body = import.integer(&body.into());
        let matched = KernelMatch::new(
            KernelType::Integer,
            scrutinee,
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![c, integer],
                    binding_names: BindingNames::written(&["item".into(), "integer_item".into()]),
                },
                body,
            )],
        )
        .unwrap();
        let names = BTreeMap::from([
            (scrutinee_id, "payload".into()),
            (Variable(991961), "item".into()),
        ]);
        let result = raise_match(
            &matched,
            ParameterBinding::default(),
            &ExecutionState::new(),
            &names,
        )
        .unwrap();
        let SyntaxTerm::AlgebraicMatch { arms, .. } = &result else {
            panic!()
        };
        // `item` already names a free variable of the body, so that binder is
        // fresh; `integer_item` shadows nothing and keeps its written name.
        assert!(matches!(arms[0].bindings[0], SurfaceBinder::Generated(_)));
        assert_eq!(
            arms[0].bindings[1],
            SurfaceBinder::Written("integer_item".into())
        );
        assert_ne!(arms[0].bindings[0], arms[0].bindings[1]);
        let text = crate::surface::diagnostics::describe_contract_expression(&result);
        assert!(
            text.contains(&format!("to_integer(({} as int32))", arms[0].bindings[0])),
            "{text}"
        );
        assert!(text.contains(&arms[0].bindings[1].to_string()), "{text}");
        assert!(text.contains(" + item"), "{text}");
    }
}
