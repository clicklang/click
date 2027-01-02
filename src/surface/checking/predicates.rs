use super::*;

pub(in crate::surface) fn reveal_predicate_application(
    spec_definitions: SpecDefinitions<'_>,
    source_name: &str,
    source_arguments: &CallArguments,
    proposition: &Proposition,
    assumptions: &PureFactContext,
) -> Result<Proposition, String> {
    if spec_definitions
        .predicates
        .get(source_name)
        .is_some_and(|p| p.body().is_none())
    {
        return Err(format!("predicate `{source_name}` is abstract"));
    }
    let Proposition::Predicate { name, arguments } = proposition else {
        // Lowering can already reduce the selected application to its body.
        return Ok(proposition.clone());
    };
    if !predicate_instance_name_matches(name, source_name) {
        return Ok(proposition.clone());
    }
    let definition = spec_definitions
        .predicates
        .get(source_name)
        .ok_or_else(|| {
            format!(
                "unknown predicate `{source_name}`{}",
                crate::surface::validation::library_import_hint(source_name)
            )
        })?;
    let definition =
        instantiate_lowered_predicate_definition(definition, source_arguments, arguments)?;
    if definition.name() != name {
        return Err(format!("cannot reveal `{name}` as `{}`", definition.name()));
    }
    instantiate_predicate_definition(&definition, arguments, assumptions, spec_definitions)
}

fn predicate_instance_name_matches(instance: &str, source: &str) -> bool {
    instance == source
        || instance
            .strip_prefix(source)
            .is_some_and(|suffix| suffix.starts_with("::<"))
}

fn instantiate_lowered_predicate_definition(
    definition: &PredicateDefinition,
    source_arguments: &CallArguments,
    arguments: &[Term],
) -> Result<PredicateDefinition, String> {
    if definition.type_parameters().is_empty() {
        return Ok(definition.clone());
    }
    let mut argument_index = 1;
    let mut argument_types = Vec::new();
    for parameter in definition.parameters() {
        let actual = if parameter_is_click_array_ref(parameter) {
            argument_index += 2;
            Some(parameter.click_type().clone())
        } else {
            let actual = match arguments.get(argument_index) {
                Some(Term::ProgramValue(value)) => Some(ClickType::Program(InterfaceType::from(
                    value.retained().program_type(),
                ))),
                Some(Term::Algebraic(value)) => {
                    Some(generics::click_type_from_algebraic_value_type(
                        &value.algebraic_type().value_type(),
                    ))
                }
                _ => None,
            };
            argument_index += 1;
            actual
        };
        argument_types.push(actual);
    }
    let substitution = generics::infer_type_substitution(
        "predicate",
        definition.name(),
        definition.type_parameters(),
        definition
            .parameters()
            .iter()
            .map(|parameter| parameter.click_type()),
        source_arguments,
        argument_types,
    )?;
    generics::instantiate_predicate(definition, &substitution)
}

pub(in crate::surface) fn instantiate_predicate_definition(
    definition: &PredicateDefinition,
    arguments: &[Term],
    assumptions: &PureFactContext,
    spec_definitions: SpecDefinitions<'_>,
) -> Result<Proposition, String> {
    let body = definition
        .body()
        .ok_or_else(|| format!("predicate `{}` is abstract", definition.name()))?;
    let (state, values, array_refs) = decode_predicate_arguments(definition, arguments)?;
    // The body is lowered at the first array argument's memory. Another
    // array argument read in a different memory, `old(p)` beside `p`, keeps
    // its own: without it, `b[0]` would read the frame's memory and the
    // body would equate two reads of the same array. Then every array names
    // its state, and a pointer from none of them has no state to read.
    // Without an array argument nothing compares against the frame's point,
    // and a state-independent predicate's canonical frame stands at none.
    let mut bound_array_memories = BTreeMap::new();
    let mut arrays_at_different_states = false;
    if let Some(first) = array_refs.values().next() {
        arrays_at_different_states = array_refs
            .values()
            .any(|array_ref| array_ref.point != first.point);
        let frame_point = state.program_point();
        for (name, array_ref) in &array_refs {
            let point = if array_ref.point != frame_point {
                SpecPoint::At(array_ref.point.clone())
            } else if arrays_at_different_states {
                SpecPoint::Current
            } else {
                continue;
            };
            bound_array_memories.insert(name.clone(), point);
        }
    }
    // The body takes the route every proof-side proposition takes:
    // elaborated with the parameters bound to the decoded arguments and
    // lowered by the kernel at the decoded state.
    crate::surface::proof::lower_fixed_state_proposition_through_kernel_with(
        body.into(),
        assumptions,
        ContractEnvironment::new(&values, &array_refs),
        FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
        spec_definitions,
        crate::surface::proof::FixedStateLoweringOptions {
            bound_array_memories: Some(&bound_array_memories),
            arrays_at_different_states,
            ..Default::default()
        },
    )
}

pub(in crate::surface) fn decode_predicate_arguments(
    definition: &PredicateDefinition,
    arguments: &[Term],
) -> Result<(ExecutionState, ProgramValueBindings, ClickArrayRefs), String> {
    let expanded_len = 1 + definition
        .parameters()
        .iter()
        .map(|parameter| {
            if parameter_is_click_array_ref(parameter) {
                2
            } else {
                1
            }
        })
        .sum::<usize>();

    if arguments.len() == expanded_len {
        let Some(Term::ExecutionState(state)) = arguments.first() else {
            return Err(format!(
                "predicate `{}` is missing its resource-state state",
                definition.name()
            ));
        };
        let mut values = ProgramValueBindings::new();
        let mut array_refs = BTreeMap::new();
        let mut default_point = None;
        let mut index = 1;
        for parameter in definition.parameters() {
            if parameter_is_click_array_ref(parameter) {
                let Some(Term::ArrayReadPoint(point)) = arguments.get(index) else {
                    return Err(format!(
                        "predicate `{}` argument `{}` is missing its array-ref source",
                        definition.name(),
                        parameter.name()
                    ));
                };
                let Some(pointer) = arguments.get(index + 1).and_then(|term| match term {
                    Term::ProgramValue(value) => value.pointer(),
                    _ => None,
                }) else {
                    return Err(format!(
                        "predicate `{}` argument `{}` is missing its array-ref pointer",
                        definition.name(),
                        parameter.name()
                    ));
                };
                // The body's own reads select their versions from the state.
                let point = if point.is_whole_state_read() {
                    point.clone().for_exact_read()
                } else {
                    point.clone()
                };
                default_point.get_or_insert_with(|| point.clone());
                let element_type = parameter
                    .interface_type()
                    .to_kernel_type()
                    .subscript_type()
                    .ok_or_else(|| {
                        format!(
                            "predicate `{}` argument `{}` is not an array-ref parameter",
                            definition.name(),
                            parameter.name()
                        )
                    })?;
                values.insert(
                    parameter.name().to_string(),
                    ProgramValue::typed_pointer(pointer.address().clone(), element_type.ptr()),
                );
                array_refs.insert(
                    parameter.name().to_string(),
                    ClickArrayRef {
                        point,
                        pointer: pointer.address().clone(),
                        element_type,
                    },
                );
                index += 2;
            } else {
                let Some(Term::ProgramValue(value)) = arguments.get(index) else {
                    return Err(format!(
                        "predicate `{}` argument `{}` did not lower to a C value",
                        definition.name(),
                        parameter.name()
                    ));
                };
                values.insert_retained(parameter.name().to_string(), value.retained().clone());
                index += 1;
            }
        }
        let mut frame = state.as_ref().clone();
        if let Some(point) = default_point {
            frame.set_memory_of(&ExecutionState::at_point(&point));
        }
        return Ok((frame, values, array_refs));
    }

    Err(format!(
        "predicate `{}` has malformed lowered argument count: expected {} expanded argument term(s), got {}",
        definition.name(),
        expanded_len,
        arguments.len()
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generic_predicate_type_inference_borrows_the_stored_algebraic_type() {
        use crate::kernel::{
            AlgebraicTerm, AlgebraicTermNode, KernelTerm, KernelTermExport, KernelType,
            StoredAlgebraicTerm, TypeParameterName, Variable,
        };

        let _session = crate::kernel::VerificationSession::enter();
        let file =
            crate::surface::parser::parse_file_items("predicate same<T>(x: T, y: T) { x == y }")
                .unwrap();
        let definition = &file.predicate_definitions()[0];
        let ty = TypeParameterName::intern("RetainedPredicateType").algebraic_type();
        let root = KernelTerm::variable(KernelType::Algebraic(ty.clone()), Variable(996997));
        let frame = Term::ExecutionState(Box::new(ExecutionState::new()));
        let retained = Term::Algebraic(StoredAlgebraicTerm::from_root(root.clone()).unwrap());
        let written = Term::Algebraic(
            AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: AlgebraicTermNode::Variable(Variable(996997)),
            }
            .into(),
        );
        let exports = KernelTermExport::algebraic_export_count();
        let arguments = [frame, retained, written];
        let instance = instantiate_lowered_predicate_definition(
            definition,
            &CallArguments::default(),
            &arguments,
        )
        .unwrap();
        let expected = generics::click_type_from_algebraic_value_type(&ty.value_type());
        for parameter in instance.parameters() {
            assert_eq!(parameter.click_type(), &expected);
        }
        let refusal = decode_predicate_arguments(&instance, &arguments).unwrap_err();
        assert!(refusal.contains("did not lower to a C value"), "{refusal}");
        assert!(!root.has_cached_native_argument());
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
    }

    #[test]
    fn predicate_unfolding_binds_the_selected_word_and_refuses_it_as_an_array() {
        use crate::kernel::{ExecutionValue, KernelTerm, KernelTermExport, KernelType};
        let _session = crate::kernel::VerificationSession::enter();
        let file = crate::surface::parser::parse_file_items(
            "predicate scalar(x: uint32) { x == 0 } predicate array(p: int32[]) { p[0] == 0 }",
        )
        .unwrap();
        let state = ExecutionState::new();
        let point = state.program_point();
        let frame = Term::ExecutionState(Box::new(state));
        let root = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::UInt32),
            "predicate_operand".into(),
            vec![],
        );
        let value = Term::ProgramValue(ExecutionValue::Shared(root.clone()).into());
        let exports = KernelTermExport::machine_export_count();
        let (_, values, _) = decode_predicate_arguments(
            &file.predicate_definitions()[0],
            &[frame.clone(), value.clone()],
        )
        .unwrap();
        assert_eq!(values.get_retained("x").unwrap().root(), Some(&root));
        let refusal = decode_predicate_arguments(
            &file.predicate_definitions()[1],
            &[frame, Term::ArrayReadPoint(point), value],
        )
        .unwrap_err();
        assert!(
            refusal.contains("missing its array-ref pointer"),
            "{refusal}"
        );
        assert!(!root.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
