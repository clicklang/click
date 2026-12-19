//! Definition checking, framing, and scaling regressions for checked fold
//! read summaries. Each framing test builds its recorded history directly, so
//! the step a refusal names is pinned by the edge that produced it.

use super::*;
use crate::kernel::VerificationSession;
use crate::kernel::test_terms::*;
use crate::kernel::{
    CompareRelation, ExecutionValue, KernelTerm, MachineBinaryOp, MachineIntegerType,
};

fn enter_fold_read_test() -> VerificationSession {
    clear_fold_read_summaries();
    VerificationSession::enter()
}

const ACCUMULATOR: Variable = Variable(3_200_000);
const ITEM: Variable = Variable(3_200_001);

fn name(text: &str) -> SpecExpression {
    SpecExpression::ProgramExpression(ProgramExpression::Variable((text.to_string()).into()))
}

fn int(value: u32) -> SpecExpression {
    SpecExpression::value(crate::kernel::test_terms::int32_literal_value(value))
}

fn item() -> SpecExpression {
    SpecExpression::value(int32_value(crate::kernel::StoredMachineTerm::variable(
        crate::kernel::MachineIntegerType::Int32,
        ITEM,
    )))
}

fn read_at(elements: SpecExpression) -> SpecExpression {
    SpecExpression::MemoryLoad {
        point: SpecPoint::Current,
        pointer: Box::new(SpecExpression::PointerOffset {
            pointer: Box::new(name("v")),
            elements: Box::new(elements),
            byte_width: 4,
        }),
        value_type: ProgramType::Int32,
        exact: false,
    }
}

fn is_zero(value: SpecExpression) -> SpecProposition {
    SpecProposition::Comparison {
        left: value,
        operator: ComparisonOperator::Equal,
        right: int(0),
    }
}

/// `to_integer(if <read> == 0 { then } else { else })`.
fn counted(
    condition: SpecExpression,
    then: SpecExpression,
    otherwise: SpecExpression,
) -> SpecIntegerExpression {
    SpecIntegerExpression::FromMachine(Box::new(SpecExpression::If {
        condition: Box::new(is_zero(condition)),
        then_branch: Box::new(then),
        else_branch: Box::new(otherwise),
    }))
}

fn fold(
    start: SpecExpression,
    end: SpecExpression,
    initial: SpecIntegerExpression,
    step: SpecIntegerExpression,
) -> SpecIntegerExpression {
    SpecIntegerExpression::RangeFold {
        names: Default::default(),
        index: SpecIntegerRangeFoldIndex::Int32 {
            start: Box::new(start),
            end: Box::new(end),
        },
        initial: Box::new(initial),
        accumulator: ACCUMULATOR,
        item: ITEM,
        body: Box::new(SpecIntegerExpression::Add(
            Box::new(SpecIntegerExpression::Term(
                IntegerTerm::Variable(ACCUMULATOR).into(),
            )),
            Box::new(step),
        )),
    }
}

fn zero() -> SpecIntegerExpression {
    SpecIntegerExpression::Term(IntegerTerm::constant_i64(0).into())
}

/// The DFS example's `unmarked(v, lo, hi)`.
fn unmarked_body() -> SpecIntegerExpression {
    fold(
        name("lo"),
        name("hi"),
        zero(),
        counted(read_at(item()), int(1), int(0)),
    )
}

fn parameters() -> Vec<(String, ProgramType)> {
    vec![
        ("v".to_string(), ProgramType::Int32Pointer),
        ("lo".to_string(), ProgramType::Int32),
        ("hi".to_string(), ProgramType::Int32),
    ]
}

fn definition(body: SpecIntegerExpression) -> FoldReadDefinition {
    FoldReadDefinition::new("unmarked", parameters(), body)
}

fn check(body: SpecIntegerExpression) -> Result<CheckedFoldReadSummary, FoldReadDecline> {
    CheckedFoldReadSummary::check(&definition(body))
}

#[test]
fn the_unmarked_fold_admits_a_summary_of_its_own_interval() {
    let summary = check(unmarked_body()).expect("unmarked is in the checked subset");
    assert_eq!(summary.array_parameter, 0);
    assert_eq!(summary.start, FoldEndpointTemplate::Parameter(1));
    assert_eq!(summary.end, FoldEndpointTemplate::Parameter(2));
    assert_eq!(summary.element_width, 4);
}

#[test]
fn repeated_reads_in_the_condition_and_both_arms_are_one_support() {
    let body = fold(
        name("lo"),
        name("hi"),
        zero(),
        counted(read_at(item()), read_at(item()), read_at(item())),
    );
    check(body).expect("repeated exact reads are allowed");
}

#[test]
fn literal_endpoints_and_scalar_parameters_in_the_body_are_allowed() {
    let body = fold(
        int(0),
        name("hi"),
        SpecIntegerExpression::Term(IntegerTerm::constant_i64(7).into()),
        counted(read_at(item()), name("lo"), int(0)),
    );
    let summary = check(body).expect("literals and scalar parameters read no memory");
    assert_eq!(summary.start, FoldEndpointTemplate::Literal(0));
}

/// Every unsupported pattern the design names declines the whole definition.
#[test]
fn each_unsupported_read_pattern_declines_the_whole_definition() {
    let plus_one = SpecExpression::Add(Box::new(item()), Box::new(int(1)));
    let cases: Vec<(&str, SpecIntegerExpression, FoldReadDecline)> = vec![
        (
            "v[k + 1]",
            fold(
                name("lo"),
                name("hi"),
                zero(),
                counted(read_at(plus_one), int(1), int(0)),
            ),
            FoldReadDecline::ReadOutsideFoldIndex,
        ),
        (
            "v[v[k]]",
            fold(
                name("lo"),
                name("hi"),
                zero(),
                counted(read_at(read_at(item())), int(1), int(0)),
            ),
            FoldReadDecline::ReadOutsideFoldIndex,
        ),
        (
            "a branch reading v[hi]",
            fold(
                name("lo"),
                name("hi"),
                zero(),
                counted(read_at(item()), read_at(name("hi")), int(0)),
            ),
            FoldReadDecline::ReadOutsideFoldIndex,
        ),
        (
            "v passed to an opaque helper",
            fold(
                name("lo"),
                name("hi"),
                zero(),
                SpecIntegerExpression::PureFunctionApplication {
                    call: crate::kernel::SpecPureCall::fixture(
                        "helper".into(),
                        crate::kernel::KernelType::Integer,
                        vec![SpecPureFunctionArgument::ArrayRef {
                            point: Some(SpecPoint::Current),
                            pointer: name("v"),
                            element_type: ProgramType::Int32,
                        }],
                    ),
                },
            ),
            FoldReadDecline::UnsupportedConstruct("a function call".into()),
        ),
        (
            "recursion",
            fold(
                name("lo"),
                name("hi"),
                zero(),
                SpecIntegerExpression::PureFunctionApplication {
                    call: crate::kernel::SpecPureCall::fixture(
                        "unmarked".into(),
                        crate::kernel::KernelType::Integer,
                        vec![],
                    ),
                },
            ),
            FoldReadDecline::UnsupportedConstruct("a function call".into()),
        ),
        (
            "a nested fold",
            fold(name("lo"), name("hi"), zero(), unmarked_body()),
            FoldReadDecline::UnsupportedConstruct("a nested fold".into()),
        ),
        (
            "a computed constant in an endpoint",
            fold(
                name("lo"),
                SpecExpression::value(ExecutionValue::Shared(KernelTerm::machine_binary_shared(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    [KernelTerm::int32_literal(0), KernelTerm::int32_literal(1)],
                ))),
                zero(),
                counted(read_at(item()), int(1), int(0)),
            ),
            FoldReadDecline::UnsupportedEndpoint,
        ),
        (
            "a read in an endpoint",
            fold(
                name("lo"),
                read_at(int(0)),
                zero(),
                counted(read_at(item()), int(1), int(0)),
            ),
            FoldReadDecline::UnsupportedEndpoint,
        ),
        (
            "a read in the initial accumulator",
            fold(
                name("lo"),
                name("hi"),
                SpecIntegerExpression::FromMachine(Box::new(read_at(name("lo")))),
                counted(read_at(item()), int(1), int(0)),
            ),
            FoldReadDecline::UnsupportedInitialValue("it reads the array".into()),
        ),
        (
            "the array pointer used as a value",
            fold(
                name("lo"),
                name("hi"),
                zero(),
                counted(name("v"), int(1), int(0)),
            ),
            FoldReadDecline::UnsupportedConstruct("the array pointer used as a value".into()),
        ),
        (
            "a read at another program point",
            fold(
                name("lo"),
                name("hi"),
                zero(),
                counted(
                    SpecExpression::MemoryLoad {
                        point: SpecPoint::FunctionEntry,
                        pointer: Box::new(SpecExpression::PointerOffset {
                            pointer: Box::new(name("v")),
                            elements: Box::new(item()),
                            byte_width: 4,
                        }),
                        value_type: ProgramType::Int32,
                        exact: false,
                    },
                    int(1),
                    int(0),
                ),
            ),
            FoldReadDecline::UnsupportedConstruct("a read at another program point".into()),
        ),
        (
            "a byte-wide read",
            fold(
                name("lo"),
                name("hi"),
                zero(),
                counted(
                    SpecExpression::MemoryLoad {
                        point: SpecPoint::Current,
                        pointer: Box::new(SpecExpression::PointerOffset {
                            pointer: Box::new(name("v")),
                            elements: Box::new(item()),
                            byte_width: 1,
                        }),
                        value_type: ProgramType::UInt8,
                        exact: false,
                    },
                    int(1),
                    int(0),
                ),
            ),
            FoldReadDecline::ReadOutsideFoldIndex,
        ),
        (
            "the accumulator in the initial value",
            fold(
                name("lo"),
                name("hi"),
                SpecIntegerExpression::Term(IntegerTerm::Variable(ACCUMULATOR).into()),
                counted(read_at(item()), int(1), int(0)),
            ),
            FoldReadDecline::UnsupportedInitialValue("a free Integer variable".into()),
        ),
        (
            "not a fold",
            SpecIntegerExpression::FromMachine(Box::new(read_at(name("lo")))),
            FoldReadDecline::NotATopLevelInt32Fold,
        ),
    ];
    for (label, body, expected) in cases {
        assert_eq!(check(body), Err(expected), "{label}");
    }
}

#[test]
fn a_second_array_or_a_non_int32_parameter_declines() {
    let mut two_arrays = parameters();
    two_arrays.push(("w".to_string(), ProgramType::Int32Pointer));
    assert!(matches!(
        CheckedFoldReadSummary::check(&FoldReadDefinition::new(
            "unmarked",
            two_arrays,
            unmarked_body()
        )),
        Err(FoldReadDecline::UnsupportedParameters(_))
    ));
    let mut wide = parameters();
    wide.push(("x".to_string(), ProgramType::Int64));
    assert!(matches!(
        CheckedFoldReadSummary::check(&FoldReadDefinition::new("unmarked", wide, unmarked_body())),
        Err(FoldReadDecline::UnsupportedParameters(_))
    ));
}

#[test]
fn a_changed_body_under_one_name_poisons_the_registry_until_reset() {
    {
        let _session = enter_fold_read_test();
        register_fold_read_definition(definition(unmarked_body()));
        assert!(registered_fold_read_summary("unmarked").is_ok());
        // Re-registering the same body is idempotent.
        register_fold_read_definition(definition(unmarked_body()));
        assert!(registered_fold_read_summary("unmarked").is_ok());
        let changed = fold(
            name("lo"),
            name("hi"),
            zero(),
            counted(read_at(item()), int(2), int(0)),
        );
        register_fold_read_definition(definition(changed));
        assert_eq!(
            registered_fold_read_summary("unmarked"),
            Err(FoldReadUnavailable::Conflicting)
        );
    }
    {
        // A fresh registry forgets the old body, and a body that reads outside
        // its interval gets no summary under the same name.
        let _session = enter_fold_read_test();
        assert_eq!(
            registered_fold_read_summary("unmarked"),
            Err(FoldReadUnavailable::NotRegistered)
        );
        let outside = fold(
            name("lo"),
            name("hi"),
            zero(),
            counted(read_at(name("hi")), int(1), int(0)),
        );
        register_fold_read_definition(definition(outside));
        assert_eq!(
            registered_fold_read_summary("unmarked"),
            Err(FoldReadUnavailable::Declined(
                FoldReadDecline::ReadOutsideFoldIndex
            ))
        );
    }
}

// ---------------------------------------------------------------------------
// Framing
// ---------------------------------------------------------------------------

fn bv(variable: u32) -> KernelTerm {
    int32_var(Variable(u64::from(variable)))
}

/// An `int32` array parameter's base, spelled as the kernel spells one.
fn parameter_base(variable: u32) -> Address {
    Address::new(AddressBase::ExternalArgument, scale_int32(bv(variable), 4))
}

fn element(base: &Address, index: KernelTerm) -> Address {
    base.with_offset(AddressOffset::add(
        base.offset.clone(),
        scale_int32(index, 4),
    ))
}

fn byte_offset(pointer: &Address, bytes: i64) -> Address {
    pointer.with_offset(AddressOffset::add(
        pointer.offset.clone(),
        AddressOffset::constant(bytes),
    ))
}

fn one() -> ProgramValue {
    crate::kernel::test_terms::int32_literal_value(1)
}

fn application(
    memory: &SymbolicMemory,
    base: &Address,
    start: KernelTerm,
    end: KernelTerm,
) -> SharedPureApplication {
    SharedPureApplication::intern(
        "unmarked".into(),
        vec![
            PureFunctionArgument::ArrayRef {
                point: Some(crate::kernel::ProgramPoint::of_memory(memory)),
                pointer: ProgramValue::Pointer(Pointer::new(
                    base.clone(),
                    ProgramType::Int32Pointer,
                )),
                element_type: ProgramType::Int32,
            },
            PureFunctionArgument::from(int32_index(start)),
            PureFunctionArgument::from(int32_index(end)),
        ],
    )
}

fn fact(condition: impl Into<crate::kernel::StoredConditionTerm>) -> Proposition {
    Proposition::condition_is(condition, true)
}

fn le(left: KernelTerm, right: KernelTerm) -> Proposition {
    fact(
        crate::kernel::StoredConditionTerm::written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            [view(&left), view(&right)],
        ),
    )
}

fn lt(left: KernelTerm, right: KernelTerm) -> Proposition {
    fact(
        crate::kernel::StoredConditionTerm::written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessThan,
            [view(&left), view(&right)],
        ),
    )
}

fn context(facts: &[Proposition]) -> PureFactContext {
    facts
        .iter()
        .cloned()
        .fold(PureFactContext::new(), PureFactContext::assume_proposition)
}

fn register_unmarked() {
    register_fold_read_definition(definition(unmarked_body()));
}

fn frame(
    left: &SharedPureApplication,
    right: &SharedPureApplication,
    facts: &[Proposition],
) -> Result<usize, FoldFrameRefusal> {
    frame_fold_applications(left, right, &context(facts))
}

const V: u32 = 1_000;
const LO: u32 = 1_001;
const HI: u32 = 1_002;
const J: u32 = 1_003;
const N: u32 = 1_004;
const W: u32 = 1_005;

fn is_store_refusal(result: &Result<usize, FoldFrameRefusal>) -> bool {
    matches!(
        result,
        Err(FoldFrameRefusal::StepNotShownOutside { step: "store", .. })
    )
}

#[test]
fn a_store_at_the_exact_upper_endpoint_misses_the_prefix() {
    let _session = enter_fold_read_test();
    register_unmarked();
    let v = parameter_base(V);
    let before = SymbolicMemory::new();
    let after = before.clone().store(element(&v, bv(HI)), one());
    let old = application(&before, &v, int32_literal(0), bv(HI));
    let new = application(&after, &v, int32_literal(0), bv(HI));
    assert_eq!(frame(&old, &new, &[]), Ok(1));
    // Symmetric: the rule proves an equality.
    assert_eq!(frame(&new, &old, &[]), Ok(1));
}

#[test]
fn a_store_inside_the_range_is_refused() {
    let _session = enter_fold_read_test();
    register_unmarked();
    let v = parameter_base(V);
    let before = SymbolicMemory::new();
    // `v[hi - 1]`, the last cell of `[lo, hi)`.
    let last = int32_difference(bv(HI), int32_literal(1));
    let after = before.clone().store(element(&v, last.clone()), one());
    let old = application(&before, &v, bv(LO), bv(HI));
    let new = application(&after, &v, bv(LO), bv(HI));
    assert!(is_store_refusal(&frame(&old, &new, &[lt(bv(LO), bv(HI))])));
    // `v[lo]` with `lo < hi`.
    let after = before.clone().store(element(&v, bv(LO)), one());
    let new = application(&after, &v, bv(LO), bv(HI));
    assert!(is_store_refusal(&frame(&old, &new, &[lt(bv(LO), bv(HI))])));

    // The same symbolic store crosses the fold only with an outside bound.
    let after = before.clone().store(element(&v, bv(J)), one());
    let new = application(&after, &v, bv(LO), bv(HI));
    let inside = [le(bv(LO), bv(J)), lt(bv(J), bv(HI))];
    assert!(is_store_refusal(&frame(&old, &new, &inside)));
    assert_eq!(frame(&old, &new, &[le(bv(HI), bv(J))]), Ok(1));
}

#[test]
fn a_store_below_a_nonzero_lower_endpoint_needs_its_order_fact() {
    let _session = enter_fold_read_test();
    register_unmarked();
    let v = parameter_base(V);
    let before = SymbolicMemory::new();
    let after = before.clone().store(element(&v, bv(J)), one());
    let old = application(&before, &v, bv(LO), bv(HI));
    let new = application(&after, &v, bv(LO), bv(HI));
    assert_eq!(frame(&old, &new, &[lt(bv(J), bv(LO))]), Ok(1));
    // The missing bound is not guessed.
    assert!(is_store_refusal(&frame(&old, &new, &[])));
    // `j <= lo` is not enough: `j == lo` writes the first cell.
    assert!(is_store_refusal(&frame(&old, &new, &[le(bv(J), bv(LO))])));
    // `hi <= j` is the other side.
    assert_eq!(frame(&old, &new, &[le(bv(HI), bv(J))]), Ok(1));
}

#[test]
fn byte_widths_decide_partial_overlap_of_the_boundary_cells() {
    let _session = enter_fold_read_test();
    register_unmarked();
    let v = parameter_base(V);
    let before = SymbolicMemory::new();
    let old = application(&before, &v, bv(LO), bv(HI));
    let last = int32_difference(bv(HI), int32_literal(1));
    let wide = ProgramValue::int64_literal(0);
    // An eight-byte store at `v + 4*(hi - 1)` covers the last cell and the
    // endpoint cell. Nothing may separate it, even with `hi - 1 >= lo`.
    let after = before
        .clone()
        .store(element(&v, last.clone()), wide.clone());
    let new = application(&after, &v, bv(LO), bv(HI));
    assert!(is_store_refusal(&frame(
        &old,
        &new,
        &[le(bv(LO), last.clone())]
    )));
    // An eight-byte store at the endpoint cell starts past the last cell.
    let after = before.clone().store(element(&v, bv(HI)), wide.clone());
    let new = application(&after, &v, bv(LO), bv(HI));
    assert_eq!(frame(&old, &new, &[]), Ok(1));
    // One byte just below the endpoint cell is the last cell's top byte.
    let after = before.clone().store(
        byte_offset(&element(&v, bv(HI)), -1),
        crate::kernel::uint8(7),
    );
    let new = application(&after, &v, bv(LO), bv(HI));
    assert!(is_store_refusal(&frame(&old, &new, &[])));
    // An eight-byte store ending exactly at the first cell needs `j + 1 < lo`,
    // which this rule does not derive: it declines rather than guess.
    let after = before.clone().store(element(&v, bv(J)), wide);
    let new = application(&after, &v, bv(LO), bv(HI));
    assert!(is_store_refusal(&frame(&old, &new, &[lt(bv(J), bv(LO))])));
    // A two-byte store in the top half of the cell below the start misses it.
    let below = int32_difference(bv(LO), int32_literal(1));
    let after = before.clone().store(
        byte_offset(&element(&v, below.clone()), 2),
        crate::kernel::int16(7),
    );
    let new = application(&after, &v, bv(LO), bv(HI));
    assert_eq!(frame(&old, &new, &[lt(below, bv(LO))]), Ok(1));
}

#[test]
fn an_alias_needs_a_stated_separation_with_checked_membership() {
    let _session = enter_fold_read_test();
    register_unmarked();
    let a = parameter_base(V);
    let b = parameter_base(W);
    let before = SymbolicMemory::new();
    let after = before.clone().store(element(&b, bv(J)), one());
    let old = application(&before, &a, int32_literal(0), bv(N));
    let new = application(&after, &a, int32_literal(0), bv(N));
    // Distinct parameter names establish nothing: `a` and `b` may be one
    // object.
    assert!(is_store_refusal(&frame(&old, &new, &[])));
    let separate = Proposition::ResourceSeparate {
        left: Box::new(Resource::Memory(int32_range(
            a.clone(),
            int32_literal(0),
            bv(N),
        ))),
        right: Box::new(Resource::Memory(int32_range(
            b.clone(),
            int32_literal(0),
            bv(N),
        ))),
    };
    let in_b = [le(int32_literal(0), bv(J)), lt(bv(J), bv(N))];
    let mut facts = vec![separate.clone()];
    facts.extend(in_b.iter().cloned());
    assert_eq!(frame(&old, &new, &facts), Ok(1));
    // The write must be shown inside the separated side.
    assert!(is_store_refusal(&frame(
        &old,
        &new,
        std::slice::from_ref(&separate)
    )));
    // And the interval inside the other: `[0, n + 1)` is not inside `[0, n)`.
    let longer = int32_sum(bv(N), int32_literal(1));
    let old_longer = application(&before, &a, int32_literal(0), longer.clone());
    let new_longer = application(&after, &a, int32_literal(0), longer);
    assert!(is_store_refusal(&frame(&old_longer, &new_longer, &facts)));
}

#[test]
fn fold_interval_resolves_a_named_bound_at_its_selected_site_without_export() {
    let _session = enter_fold_read_test();
    let summary = check(unmarked_body()).unwrap();
    let memory = SymbolicMemory::new();
    let pointer = Address::symbolic(Variable(3_200_017));
    let read = read_root(
        MachineIntegerType::Int32,
        ProgramPoint::of_memory(&memory),
        pointer.clone(),
        LoadKind::Int32,
    );
    let (name, definition) = name_integer_read(&read);
    let lower = int32_sum(bv(LO), int32_literal(1));
    let call = application(
        &memory,
        &parameter_base(V),
        lower.clone(),
        definition.clone(),
    );
    let [
        array,
        PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(start)),
        PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(end)),
    ] = call.arguments()
    else {
        panic!("shared fold bounds")
    };
    assert_eq!(start.shared_operand(), Some(&lower));
    assert_eq!(end.shared_operand(), Some(&definition));
    let shared_name = application(&memory, &parameter_base(V), lower.clone(), int32_var(name));
    let ordinary = application(&memory, &parameter_base(V), bv(LO), bv(HI));
    let named = SharedPureApplication::intern(
        "unmarked".into(),
        vec![
            array.clone(),
            PureFunctionArgument::from(start.clone()),
            PureFunctionArgument::from(int32_value(int32_var(name))),
        ],
    );
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    let (expected, _, _) = view(&definition).read_point().unwrap();
    let plain = summary.instantiate(&ordinary).unwrap();
    assert_eq!(plain.start.producer(), &bv(LO));
    assert_eq!(plain.end.producer(), &bv(HI));
    assert_eq!(
        summary.instantiate(&call).unwrap().end.producer(),
        &definition
    );
    for input in [&named, &shared_name, &call] {
        let interval = summary.instantiate(input).unwrap();
        assert_eq!(interval.start.shared_operand(), Some(&lower));
        let (point, address, kind) = interval.end.operand_view().read_point().unwrap();
        assert!(point.written_read_key() == expected.written_read_key());
        assert_eq!(address, &pointer);
        assert_eq!(kind, LoadKind::Int32);
    }
    assert!(!definition.has_cached_machine_leaf());
    assert!(!read.has_cached_machine_leaf());
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
}

#[test]
fn changed_endpoints_or_base_pointers_are_not_framed() {
    let _session = enter_fold_read_test();
    register_unmarked();
    let v = parameter_base(V);
    let before = SymbolicMemory::new();
    let after = before.clone().store(element(&v, bv(HI)), one());
    let old = application(&before, &v, int32_literal(0), bv(HI));
    let longer = int32_sum(bv(HI), int32_literal(1));
    let changed_end = application(&after, &v, int32_literal(0), longer);
    assert!(matches!(
        frame(&old, &changed_end, &[]),
        Err(FoldFrameRefusal::ApplicationsDiffer { .. })
    ));
    let changed_base = application(&after, &parameter_base(W), int32_literal(0), bv(HI));
    assert!(matches!(
        frame(&old, &changed_base, &[]),
        Err(FoldFrameRefusal::ApplicationsDiffer { .. })
    ));
}

#[test]
fn an_empty_fold_crosses_any_store_only_when_emptiness_is_checked() {
    let _session = enter_fold_read_test();
    register_unmarked();
    let v = parameter_base(V);
    let before = SymbolicMemory::new();
    let after = before.clone().store(element(&v, bv(J)), one());
    let old = application(&before, &v, bv(LO), bv(HI));
    let new = application(&after, &v, bv(LO), bv(HI));
    assert_eq!(frame(&old, &new, &[le(bv(HI), bv(LO))]), Ok(1));
    // Unknown order is not emptiness.
    assert!(is_store_refusal(&frame(&old, &new, &[])));
    // `lo <= hi` is not emptiness either.
    assert!(is_store_refusal(&frame(&old, &new, &[le(bv(LO), bv(HI))])));
}

#[test]
fn a_lifetime_end_of_the_array_is_never_crossed() {
    let _session = enter_fold_read_test();
    register_unmarked();
    let block = AddressBase::from("local:f:buffer");
    let base = Address::new(block.clone(), AddressOffset::constant(0));
    let declared = SymbolicMemory::new().with_block(block.clone(), 16);
    let ended = declared.without_local_block(&block);
    let old = application(&declared, &base, int32_literal(0), int32_literal(0));
    let new = application(&ended, &base, int32_literal(0), int32_literal(0));
    // Even an empty fold keeps the conservative lifetime rule.
    assert!(matches!(
        frame(&old, &new, &[]),
        Err(FoldFrameRefusal::StepNotShownOutside {
            step: "LocalLifetimeEnded",
            ..
        })
    ));
    // Another object's lifetime end is the block rule's to cross.
    let other = AddressBase::from("local:f:other");
    let both = declared.clone().with_block(other.clone(), 4);
    let other_ended = both.without_local_block(&other);
    let old = application(&both, &base, int32_literal(0), int32_literal(2));
    let new = application(&other_ended, &base, int32_literal(0), int32_literal(2));
    assert_eq!(frame(&old, &new, &[]), Ok(1));
}

#[test]
fn a_call_is_framed_only_by_its_checked_write_set() {
    let _session = enter_fold_read_test();
    register_unmarked();
    let v = parameter_base(V);
    let before = SymbolicMemory::new();
    let havoc = |start: KernelTerm, end: KernelTerm| {
        before.clone().with_call_memory_havoc(
            Variable(2_000),
            &[int32_range(v.clone(), start, end)],
            &PureFactContext::new(),
            None,
        )
    };
    let old = application(&before, &v, int32_literal(0), bv(HI));
    // The callee may write `[hi, n)`: outside the prefix, once `hi <= n`.
    let after = havoc(bv(HI), bv(N));
    let new = application(&after, &v, int32_literal(0), bv(HI));
    assert_eq!(frame(&old, &new, &[le(bv(HI), bv(N))]), Ok(1));
    // A reversed write set is not read as empty.
    assert!(matches!(
        frame(&old, &new, &[]),
        Err(FoldFrameRefusal::StepNotShownOutside { step: "call", .. })
    ));
    // `[hi - 1, n)` writes the last cell.
    let after = havoc(int32_difference(bv(HI), int32_literal(1)), bv(N));
    let new = application(&after, &v, int32_literal(0), bv(HI));
    assert!(matches!(
        frame(&old, &new, &[le(bv(HI), bv(N))]),
        Err(FoldFrameRefusal::StepNotShownOutside { step: "call", .. })
    ));
}

#[test]
fn sibling_and_unrelated_histories_and_unsummarized_functions() {
    let v = parameter_base(V);
    // A state built in an earlier session carries no derivation here.
    let foreign = {
        let _session = enter_fold_read_test();
        SymbolicMemory::new().store(
            element(&v, bv(HI)),
            crate::kernel::test_terms::int32_literal_value(2),
        )
    };
    let _session = enter_fold_read_test();
    let base = SymbolicMemory::new();
    let left = base.clone().store(element(&v, bv(HI)), one());
    let right = base.clone().store(
        Address::new(
            AddressBase::from("local:f:other"),
            AddressOffset::constant(0),
        ),
        one(),
    );
    let old = application(&left, &v, int32_literal(0), bv(HI));
    let new = application(&right, &v, int32_literal(0), bv(HI));
    assert!(matches!(
        frame(&old, &new, &[]),
        Err(FoldFrameRefusal::NoSummary {
            reason: FoldReadUnavailable::NotRegistered,
            ..
        })
    ));
    register_unmarked();
    // Two siblings of one state agree on the prefix when both steps back
    // to their common state miss it.
    assert_eq!(frame(&old, &new, &[]), Ok(2));
    // A sibling that wrote inside the prefix does not.
    let inside = base.clone().store(element(&v, int32_literal(0)), one());
    let inside = application(&inside, &v, int32_literal(0), bv(HI));
    assert!(is_store_refusal(&frame(
        &old,
        &inside,
        &[lt(int32_literal(0), bv(HI))]
    )));
    // A state with no recorded history reaches no common state.
    let foreign = application(&foreign, &v, int32_literal(0), bv(HI));
    assert!(matches!(
        frame(&old, &foreign, &[]),
        Err(FoldFrameRefusal::UnrelatedStates { .. })
    ));
}

#[test]
fn a_declined_definition_frames_nothing_even_across_an_unrelated_store() {
    let _session = enter_fold_read_test();
    // `peek` reads `v[hi]` in its body: exactly the cell a store at the
    // endpoint writes. Its support is not narrowed to the fold's range.
    let peek = fold(
        name("lo"),
        name("hi"),
        zero(),
        counted(read_at(name("hi")), int(1), int(0)),
    );
    register_fold_read_definition(definition(peek));
    let v = parameter_base(V);
    let before = SymbolicMemory::new();
    let after = before.clone().store(element(&v, bv(HI)), one());
    let old = application(&before, &v, int32_literal(0), bv(HI));
    let new = application(&after, &v, int32_literal(0), bv(HI));
    assert!(matches!(
        frame(&old, &new, &[]),
        Err(FoldFrameRefusal::NoSummary {
            reason: FoldReadUnavailable::Declined(FoldReadDecline::ReadOutsideFoldIndex),
            ..
        })
    ));
}

#[test]
fn a_transport_rewrites_only_fold_application_states() {
    let _session = enter_fold_read_test();
    register_unmarked();
    let v = parameter_base(V);
    let before = SymbolicMemory::new();
    let after = before.clone().store(element(&v, bv(HI)), one());
    let old =
        IntegerTerm::PureFunctionApplication(application(&before, &v, int32_literal(0), bv(HI)));
    let new =
        IntegerTerm::PureFunctionApplication(application(&after, &v, int32_literal(0), bv(HI)));
    let equals = |term: &IntegerTerm, value: i64| {
        fact(
            crate::kernel::IntegerComparisonOperator::Equal
                .written(term.clone().into(), IntegerTerm::constant_i64(value).into()),
        )
    };
    let facts = PureFactContext::new();
    let checked = frame_fold_application_transport(&equals(&old, 0), &equals(&new, 0), &facts)
        .expect("the zero count survives the endpoint store");
    assert_eq!(checked.framed_applications, 1);
    // A changed constant is not a frame.
    assert_eq!(
        frame_fold_application_transport(&equals(&old, 0), &equals(&new, 1), &facts).map(|_| ()),
        Err(FoldFrameRefusal::ShapeMismatch)
    );
    // Nothing to frame is not a success.
    assert_eq!(
        frame_fold_application_transport(&equals(&old, 0), &equals(&old, 0), &facts).map(|_| ()),
        Err(FoldFrameRefusal::NothingToFrame)
    );
    // The equality form: `old == old` carries to `old == new`.
    let reflexive = fact(
        crate::kernel::IntegerComparisonOperator::Equal
            .written(old.clone().into(), old.clone().into()),
    );
    let bridged = fact(
        crate::kernel::IntegerComparisonOperator::Equal
            .written(old.clone().into(), new.clone().into()),
    );
    frame_fold_application_transport(&reflexive, &bridged, &facts)
        .expect("the application equality is the checked bridge");
}

// ---------------------------------------------------------------------------
// Scaling
// ---------------------------------------------------------------------------

fn assert_linear(axis: &str, samples: &[(usize, usize)]) {
    eprintln!("{axis} (size, units): {samples:?}");
    for [(small, small_work), (large, large_work)] in samples.array_windows() {
        let allowed = (*large as f64 / *small as f64) * 1.25;
        let ratio = *large_work as f64 / (*small_work).max(1) as f64;
        assert!(
            ratio <= allowed,
            "{axis}: work grew by {ratio:.2} from {small} to {large}, above {allowed:.2}: {samples:?}"
        );
    }
}

#[test]
fn an_offset_pointer_is_read_by_its_exact_byte_offset() {
    let _session = enter_fold_read_test();
    register_unmarked();
    let v = parameter_base(V);
    // `w = v + 1`, so `w[i - 2]` is `v + 4 + 4*(i - 2)`: the last cell of
    // `[0, i)`. The offset is read exactly, constant included.
    let w = byte_offset(&v, 4);
    let index = int32_difference(bv(HI), int32_literal(2));
    let before = SymbolicMemory::new();
    let after = before.clone().store(element(&w, index.clone()), one());
    let old = application(&before, &v, int32_literal(0), bv(HI));
    let new = application(&after, &v, int32_literal(0), bv(HI));
    // With the index at or past the end, the write starts past the range.
    assert_eq!(frame(&old, &new, &[le(bv(HI), index.clone())]), Ok(1));
    // Without a fact the write is not placed at all.
    assert!(is_store_refusal(&frame(&old, &new, &[])));
    // `lo <= i - 2` with the prefix `[lo, i)` does not help either: the
    // write is four bytes above `v + 4*(i - 2)`, inside the range.
    let old = application(&before, &v, bv(LO), bv(HI));
    let new = application(&after, &v, bv(LO), bv(HI));
    assert!(is_store_refusal(&frame(&old, &new, &[le(bv(LO), index)])));
}

#[test]
fn byte_fold_summary_checks_the_read_type_and_stride() {
    let mut parameters = parameters();
    parameters[0].1 = ProgramType::UInt8Pointer;
    let read = |width, value_type| SpecExpression::MemoryLoad {
        point: SpecPoint::Current,
        pointer: Box::new(SpecExpression::PointerOffset {
            pointer: Box::new(name("v")),
            elements: Box::new(item()),
            byte_width: width,
        }),
        value_type,
        exact: false,
    };
    for (width, value_type, accepted) in [
        (1, ProgramType::UInt8, true),
        (4, ProgramType::UInt8, false),
        (1, ProgramType::Int32, false),
    ] {
        let body = fold(
            name("lo"),
            name("hi"),
            zero(),
            SpecIntegerExpression::FromMachine(Box::new(SpecExpression::Cast(
                Box::new(read(width, value_type)),
                ProgramType::Int32,
            ))),
        );
        let result = CheckedFoldReadSummary::check(&FoldReadDefinition::new(
            "byte_sum",
            parameters.clone(),
            body,
        ));
        assert_eq!(result.is_ok(), accepted);
        if let Ok(summary) = result {
            assert_eq!(summary.element_width, 1);
        }
    }
}

#[test]
fn byte_fold_framing_refuses_overlap_and_counts_byte_endpoints() {
    let _session = enter_fold_read_test();
    let mut parameters = parameters();
    parameters[0].1 = ProgramType::UInt8Pointer;
    let read = SpecExpression::MemoryLoad {
        point: SpecPoint::Current,
        pointer: Box::new(SpecExpression::PointerOffset {
            pointer: Box::new(name("v")),
            elements: Box::new(item()),
            byte_width: 1,
        }),
        value_type: ProgramType::UInt8,
        exact: false,
    };
    register_fold_read_definition(FoldReadDefinition::new(
        "byte_sum",
        parameters,
        fold(
            name("lo"),
            name("hi"),
            zero(),
            SpecIntegerExpression::FromMachine(Box::new(read)),
        ),
    ));
    let base = Address::new(AddressBase::ExternalArgument, scale_int32(bv(V), 1));
    let at = |memory: &SymbolicMemory, element_type| {
        SharedPureApplication::intern(
            "byte_sum".into(),
            vec![
                PureFunctionArgument::ArrayRef {
                    point: Some(crate::kernel::ProgramPoint::of_memory(memory)),
                    pointer: ProgramValue::typed_pointer(base.clone(), ProgramType::UInt8Pointer),
                    element_type,
                },
                PureFunctionArgument::from(int32_index(int32_literal(0))),
                PureFunctionArgument::from(int32_index(int32_literal(2))),
            ],
        )
    };
    let before = SymbolicMemory::new();
    let old = at(&before, ProgramType::UInt8);
    let summary = registered_fold_read_summary("byte_sum").unwrap();
    let interval = summary.instantiate(&old).unwrap();
    for (bound, bits) in [(&interval.start, 0), (&interval.end, 2)] {
        assert_eq!(bound.ty(), MachineIntegerType::Int32);
        assert_eq!(bound.shared_operand(), Some(&int32_literal(bits)));
    }
    assert!(
        summary
            .instantiate(&at(&before, ProgramType::Int32))
            .is_none()
    );
    for (offset, outside) in [(0, false), (1, false), (2, true)] {
        let after = before
            .clone()
            .store(byte_offset(&base, offset), crate::kernel::uint8(7));
        let result = frame(&old, &at(&after, ProgramType::UInt8), &[]);
        if outside {
            assert_eq!(result, Ok(1));
        } else {
            assert!(is_store_refusal(&result));
        }
    }
}

#[test]
fn truncating_integer_terms_require_native_guards_before_fold_admission() {
    let checker = BodyChecker {
        parameters: &[],
        array_name: "v",
        element_type: ProgramType::Int32,
        accumulator: ACCUMULATOR,
        item: ITEM,
    };
    let a: SharedIntegerTerm = IntegerTerm::var(ACCUMULATOR).into();
    let b: SharedIntegerTerm = IntegerTerm::constant_i64(0).into();
    for term in [
        IntegerTerm::TruncatingQuotient(a.clone(), b.clone()),
        IntegerTerm::TruncatingRemainder(a, b),
    ] {
        assert!(matches!(
            checker.integer_term(&term.into(), Scope::Body),
            Err(FoldReadDecline::UnsupportedConstruct(_))
        ));
    }
    for divisor in [IntegerTerm::var(ITEM), IntegerTerm::constant_i64(3)] {
        let left = Box::new(SpecIntegerExpression::FromMachine(Box::new(item())));
        let right = Box::new(SpecIntegerExpression::Term(divisor.into()));
        for expression in [
            SpecIntegerExpression::TruncatingQuotient(left.clone(), right.clone()),
            SpecIntegerExpression::TruncatingRemainder(left, right),
        ] {
            assert_eq!(
                checker.integer(&expression, Scope::Body),
                Err(FoldReadDecline::UnsupportedConstruct(
                    "a deferred truncating division".to_string()
                ))
            );
        }
    }
}

// Native write sets and separation ranges must not enter signed fold arithmetic.
#[test]
fn wide_ranges_refuse_signed_fold_framing_rules() {
    let base = Address::symbolic(Variable(984_100));
    let wide = wide_range(base.clone(), uint64_literal(0), uint64_literal(1 << 33), 4);
    let narrow = crate::kernel::test_terms::int32_literal_range(base.clone(), 0, 1);
    let interval = FoldReadInterval {
        memory: SymbolicMemory::new(),
        base: base.clone(),
        start: int32_index(int32_literal(0)),
        end: int32_index(int32_literal(1)),
        element_width: 4,
    };
    let facts = PureFactContext::new();
    assert!(!range_misses_interval(&wide, &interval, &facts));
    assert!(!range_contains_interval(&wide, &interval, &facts));
    assert!(!range_contains_access(&wide, &base, 4, &facts));
    assert!(!range_contains_range(&wide, &narrow, &facts));
    assert!(!range_contains_range(&narrow, &wide, &facts));
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/fold_read_summary/tests.rs");
}

#[test]
fn fold_transport_crosses_unconditional_cache_forgetting_but_not_an_overlapping_store() {
    let _session = enter_fold_read_test();
    register_unmarked();
    let v = parameter_base(V);
    let before = SymbolicMemory::new().with_seeded_cells(
        v.clone(),
        4,
        ProgramType::Int32,
        0,
        8,
        crate::kernel::intern_memory(SymbolicMemory::new()),
    );
    let forgotten =
        before.without_possible_aliasing_cells(&parameter_base(W), 4, &PureFactContext::new());
    assert!(matches!(
        crate::kernel::intern_memory_ref(&forgotten)
            .derivation()
            .as_deref(),
        Some(MemoryDerivation::CellsForgotten { .. })
    ));
    let old = application(&before, &v, int32_literal(0u32), int32_literal(4u32));
    let new = application(&forgotten, &v, int32_literal(0u32), int32_literal(4u32));
    assert_eq!(frame(&old, &new, &[]), Ok(1));
    let written = forgotten.store(v.clone(), one());
    assert!(is_store_refusal(&frame(
        &old,
        &application(&written, &v, int32_literal(0u32), int32_literal(4u32)),
        &[]
    )));
}

#[test]
fn shared_fold_indices_require_exact_bounds_without_export() {
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, MachineBinaryOp};
    let _session = enter_fold_read_test();
    let native = int32_sum(int32_var(ITEM), int32_var(ITEM));
    let x = KernelTerm::variable(KernelType::Program(ProgramType::Int32), ITEM);
    let root = KernelTerm::machine_binary_shared(
        MachineIntegerType::Int32,
        MachineBinaryOp::Add,
        [x.clone(), x],
    );
    let index = MachineOperandView::Shared(&root).retain(MachineIntegerType::Int32);
    let base = Address::new("retained_fold_indices".into(), AddressOffset::constant(0));
    let pointer = base.offset_by_shared_elements(index, 4);
    let interval = FoldReadInterval {
        memory: SymbolicMemory::new(),
        base,
        start: int32_index(int32_literal(0)),
        end: int32_index(int32_literal(4)),
        element_width: 4,
    };
    let bound = Proposition::condition_is(
        root_condition::signed_less_equal(int32_literal(4), native),
        true,
    );
    let empty = PureFactContext::new();
    let facts = empty.clone().assume_proposition(bound);
    let exports = KernelTermExport::machine_export_count();
    assert!(access_misses_interval(&pointer, 4, &interval, &facts));
    assert!(!access_misses_interval(&pointer, 4, &interval, &empty));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}
