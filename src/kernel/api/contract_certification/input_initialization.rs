//! Initialization promised by one admitted typed input clause. This constructs
//! a quantified entry fact; it neither enumerates cells nor consults history.
use super::*;
use crate::kernel::{KernelTerm, KernelType, MachineOperandView};

pub(in crate::kernel) fn initialized_input_range_fact(
    state: &ExecutionState,
    interface: &FunctionContractInterface,
    segment: &MemorySegment,
    range: &MemoryRange,
) -> Result<Option<Proposition>, String> {
    crate::instrumentation::record_deterministic_work(1);
    if segment.is_uninitialized() {
        return Ok(None);
    }
    let constructed = interface
        .construction_parameter()
        .and_then(|(index, _)| interface.parameters().get(index))
        .map(ProgramParameter::binding_name)
        .or_else(|| {
            (interface.aggregate_return_mode() == AggregateReturnMode::Construction)
                .then_some(&crate::kernel::CONTRACT_RESULT)
        });
    if let Some(constructed) = constructed {
        let mut names = BTreeSet::new();
        crate::kernel::loops::collect_variable_names(&segment.base, &mut names);
        if names.contains(constructed) {
            return Ok(None);
        }
    }
    Ok(initialized_segment_range_fact(state, state, segment, range))
}

/// The same promise for one plain memory clause, or `None` when its cells are
/// not one scalar type. `names` binds the clause's variables; the fact is
/// stated in the memory of `state`.
pub(in crate::kernel) fn initialized_segment_range_fact(
    state: &ExecutionState,
    names: &ExecutionState,
    segment: &MemorySegment,
    range: &MemoryRange,
) -> Option<Proposition> {
    let value_type = crate::kernel::eval::program_expression_pointee_type(names, &segment.base)?;
    // Aggregate descriptors may include padding or several differently typed
    // fields. They do not denote an array of one complete scalar cell type.
    let scalar = value_type.is_thin_pointer() || value_type.is_bool_or_numeric();
    if !scalar
        || value_type.byte_width() != range.element_width()
        || segment
            .value_runs()
            .is_some_and(|runs| runs != [(0, value_type.byte_width())])
    {
        return None;
    }
    Some(initialized_scalar_range_fact(state, range, value_type))
}

/// State the initialization guaranteed by an admitted scalar memory range.
/// The caller checks that this state holds initialized cells of `value_type`
/// throughout the range before publishing the fact.
pub(in crate::kernel) fn initialized_scalar_range_fact(
    state: &ExecutionState,
    range: &MemoryRange,
    value_type: ProgramType,
) -> Proposition {
    crate::instrumentation::record_deterministic_work(1);
    // The body holds no quantifier, so use the innermost binder directly.
    let binder = crate::kernel::quantifiers::innermost_binder();
    let format = range.kind().machine_format();
    let wide = format == MachineIntegerType::UInt64;
    let sort = Sort::ProgramInteger(format);
    let index = KernelTerm::variable(KernelType::Program(format.program_type()), *binder);
    let index_view = MachineOperandView::Shared(&index);
    let (lo, hi) = range.retained_bounds();
    let condition = |relation, operands| {
        Proposition::condition_is(
            // The bounds are encoded at the range's index type. Keep the
            // comparison that a proof writes at that type for computed bounds.
            crate::kernel::machine_integer::comparison::logical_condition_for_operand_views(
                format, relation, operands,
            ),
            true,
        )
    };
    let guard = Proposition::And(
        Box::new(condition(
            CompareRelation::LessEqual,
            [lo.operand_view(), index_view],
        )),
        Box::new(condition(
            CompareRelation::LessThan,
            [index_view, hi.operand_view()],
        )),
    );
    let defined = Proposition::MemoryReadDefined {
        point: state.memory_point(),
        at: state.observation_point_id(),
        memory: state.memory().clone(),
        pointer: range.base().offset_by_typed_elements(
            index_view,
            range.element_width(),
            wide,
            wide,
        ),
        value_type,
    };
    Proposition::ForAll {
        var: binder,
        sort,
        body: Box::new(Proposition::Implies(Box::new(guard), Box::new(defined))),
        name: BinderName::written("k"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> (ExecutionState, ProgramFunction, MemorySegment, MemoryRange) {
        let base = Address::new(
            AddressBase::Concrete("initialized-input".into()),
            AddressOffset::constant(0),
        );
        let state = ExecutionState::new().with_local(
            "p",
            ProgramValue::typed_pointer(base.clone(), ProgramType::Int32.ptr()),
        );
        let segment = MemorySegment::new(
            crate::kernel::program_expression::variable("p"),
            crate::kernel::program_expression::int32_literal(0),
            crate::kernel::program_expression::int32_literal(8),
        );
        let function = program_function(
            ProgramType::Int32,
            "input",
            vec![program_parameter("p", ProgramType::Int32.ptr())],
            program_return(crate::kernel::program_expression::int32_literal(0)),
        );
        let range = crate::kernel::test_terms::int32_literal_range(base, 0, 8);
        (state, function, segment, range)
    }

    #[test]
    #[should_panic(expected = "missing resource registration at memory input admission")]
    fn admission_rejects_a_frame_created_on_an_unrelated_graph() {
        let _session = crate::kernel::VerificationSession::enter();
        let (_, _, _, range) = fixture();
        let producer = PureFactContext::new();
        let resources = ResourceContext::new_with_equalities(&producer)
            .unchecked_with_fact(ResourceFact::own_memory(range));
        resources.admit_memory_input(&PureFactContext::new());
    }

    #[test]
    fn a_standalone_entry_refuses_a_missing_registration() {
        let _session = crate::kernel::VerificationSession::enter();
        let (_, function, segment, range) = fixture();
        let function =
            function.with_resource_summary(vec![ResourceSpec::owned_memory(segment)], vec![]);
        let (caller, _) = registered_caller(range);
        let result = crate::kernel::program_function_contract_entry(&caller, &function, &[]);
        assert!(matches!(result, Err(message) if message.contains("surface registration")));
    }

    fn registered_caller(range: MemoryRange) -> (ExecutionState, SurfaceEntryRoot) {
        let registration = SurfaceEntryRoot::empty();
        let resources = ResourceContext::new_with_equalities(registration.context())
            .unchecked_with_fact(ResourceFact::own_memory(range));
        let registration = registration.register_surface_entry(&resources);
        (
            ExecutionState::new().with_resource_context(resources),
            registration,
        )
    }

    #[test]
    fn a_surface_partition_reaches_body_opening_without_a_full_walk() {
        use crate::instrumentation::memory_index::take;
        let _session = crate::kernel::VerificationSession::enter();
        let (state, function, segment, range) = fixture();
        let function =
            function.with_resource_summary(vec![ResourceSpec::owned_memory(segment)], vec![]);
        let args = [ProgramExpression::value(
            state.locals.get_native("p").unwrap().as_ref().clone(),
        )];
        let evaluation = state.clone().with_resource_context(
            ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(range.clone())),
        );
        let mut producer = SurfaceEntryRoot::empty();
        let (resources, _) = producer
            .evaluate_surface_resources(
                &evaluation,
                function.resource_requires(),
                &[],
                &PureFactContext::new().assume_entry_clause_spans(),
                &mut ExecutionBudget::beside_live_state(),
            )
            .unwrap()
            .unwrap();
        let caller = ExecutionState::new().with_resource_context(resources);
        // Creation files the evaluator's and premise-free frames. The
        // following forks should only consume those registrations.
        let _ = take();
        let registration = producer.register_surface_entry(caller.resources());
        let surface = registration.surface_facts(&[]);
        let opened = crate::kernel::proof::OpenedContractEntry::open_with_surface(
            &caller,
            &function,
            &args,
            &surface,
            &crate::kernel::ExecutionEnvironment::new(),
            Some(&registration),
        )
        .unwrap();
        assert!(caller.resources().permits_memory_read(
            range.base(),
            4,
            opened.facts().assumptions()
        ));
        assert!(caller.resources().take_memory_input_counts().is_empty());
    }

    #[test]
    fn opening_the_body_inherits_the_caller_registration_once() {
        use crate::instrumentation::memory_index::{Site, take};
        let _session = crate::kernel::VerificationSession::enter();
        let (state, function, segment, range) = fixture();
        let function =
            function.with_resource_summary(vec![ResourceSpec::owned_memory(segment)], vec![]);
        let arguments = [ProgramExpression::value(
            state.locals.get_native("p").unwrap().as_ref().clone(),
        )];
        let _ = take();
        let (caller, registration) = registered_caller(range.clone());
        let opened = crate::kernel::proof::OpenedContractEntry::open_with_surface(
            &caller,
            &function,
            &arguments,
            &Vec::<Proposition>::new(),
            &crate::kernel::ExecutionEnvironment::new(),
            Some(&registration),
        )
        .unwrap();
        assert!(caller.resources().permits_memory_read(
            range.base(),
            4,
            opened.facts().assumptions()
        ));
        let counts = caller.resources().take_memory_input_counts();
        assert_eq!(counts[&Site::Input].calls, 1);
        assert_eq!(counts[&Site::Input].items, 1);
        assert!(!counts.contains_key(&Site::Query));
    }

    #[test]
    fn sharing_the_surface_frame_does_not_share_surface_aliases() {
        use crate::instrumentation::memory_index::{Site, take};
        let _session = crate::kernel::VerificationSession::enter();
        let (state, function, segment, range) = fixture();
        let function =
            function.with_resource_summary(vec![ResourceSpec::owned_memory(segment)], vec![]);
        let arguments = [ProgramExpression::value(
            state.locals.get_native("p").unwrap().as_ref().clone(),
        )];
        let _ = take();
        let (caller, registration) = registered_caller(range.clone());
        let alias = Address::symbolic(Variable(918_734));
        let only_surface = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::address_equal(&alias, range.base()),
            true,
        );
        let surface = registration.surface_facts(std::slice::from_ref(&only_surface));
        assert!(surface.assumptions().proves_exact(&only_surface));
        let open = |input: &ExecutionState, root: &SurfaceEntryRoot| {
            crate::kernel::proof::OpenedContractEntry::open_with_surface(
                input,
                &function,
                &arguments,
                &surface,
                &crate::kernel::ExecutionEnvironment::new(),
                Some(root),
            )
            .unwrap()
        };
        let opened = open(&caller, &registration);
        assert!(!opened.facts().assumptions().proves_exact(&only_surface));
        assert!(caller.resources().permits_memory_read(
            range.base(),
            4,
            opened.facts().assumptions()
        ));
        let counts = caller.resources().take_memory_input_counts();
        assert_eq!(counts[&Site::Input].calls, 1);
        assert!(!counts.contains_key(&Site::Query));
        // Equal descriptions from a distinct revision still need their own input.
        let (other, other_root) = registered_caller(range.clone());
        assert!(!other.resources().shares_storage_with(caller.resources()));
        let other_opened = open(&other, &other_root);
        assert!(
            !other_opened
                .facts()
                .assumptions()
                .proves_exact(&only_surface)
        );
        let counts = other.resources().take_memory_input_counts();
        assert_eq!(counts[&Site::Input].calls, 1);
        assert!(!counts.contains_key(&Site::Query));
    }

    #[test]
    fn only_admitted_initialized_clauses_publish_input_definedness() {
        for (active, uninitialized, expected) in
            [(true, false, 1), (false, false, 0), (true, true, 0)]
        {
            let (state, function, segment, range) = fixture();
            let resource = ResourceSpec::owned_memory(segment.with_uninitialized(uninitialized))
                .with_guard(SpecProposition::Comparison {
                    left: SpecExpression::value(int32(0)),
                    operator: ComparisonOperator::Equal,
                    right: SpecExpression::value(int32(if active { 0 } else { 1 })),
                });
            let function = function.with_resource_summary(vec![resource], vec![]);
            let arguments = vec![ProgramExpression::value(
                state.locals.get_native("p").unwrap().as_ref().clone(),
            )];
            let (caller, registration) = registered_caller(range);
            let (_, facts, _, _) = super::super::program_function_contract_entry_facts(
                &caller,
                &function,
                &arguments,
                Some(&registration),
            )
            .unwrap();
            assert_eq!(
                facts
                    .iter()
                    .filter(|fact| fact.origin() == ContractEntryFactOrigin::ClauseInitialized)
                    .count(),
                expected,
                "active={active}, uninitialized={uninitialized}"
            );
        }
    }

    mod scaling_tests {
        include!(
            "../../../scaling_tests/kernel/api/contract_certification/input_initialization.rs"
        );
    }
}
