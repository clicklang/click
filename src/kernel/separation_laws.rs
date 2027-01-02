//! Trusted separation rules. Constructors retain exactly the written premises;
//! they do not search the fact store or inspect memory history.
use super::prelude::*;
use crate::kernel::proof::term_rewrite::TermRewrite;

/// The premise of the element law, on the selected index words in
/// their original format. Its construction does not establish it.
pub fn distinct_element_indices(
    format: MachineIntegerType,
    i: MachineOperandView<'_>,
    j: MachineOperandView<'_>,
) -> Proposition {
    // The 64-bit equality constructor folds identical written indices.
    let equal = if format != MachineIntegerType::Int32
        && crate::kernel::machine_operand_syntax_cmp(i, j).is_eq()
    {
        StoredConditionTerm::constant(true)
    } else {
        StoredConditionTerm::machine_compare(format, CompareRelation::Equal, [i, j])
    };
    Proposition::condition_is(equal, false)
}

/// `(to_integer(end) - to_integer(start) + extra) * width <= 2^64`: the bytes
/// from element `start` to `extra` elements past `end` go round the 64-bit
/// address space at most once. An element's offset is exact and its address is
/// that offset modulo 2^64, so elements farther apart can share addresses.
fn spans_one_address_space(
    format: MachineIntegerType,
    width: u32,
    start: MachineOperandView<'_>,
    end: MachineOperandView<'_>,
    extra: i64,
) -> Proposition {
    let observe = |operand: MachineOperandView<'_>| {
        operand
            .observe(format)
            .expect("separation laws admit machine integer indices")
    };
    let elements = IntegerTerm::add(
        IntegerTerm::subtract(observe(end), observe(start)),
        IntegerTerm::constant_i64(extra),
    );
    Proposition::condition_is(
        IntegerComparisonOperator::LessEqual.condition(
            IntegerTerm::multiply(elements, IntegerTerm::constant_i64(i64::from(width))),
            IntegerTerm::constant((1u128 << 64).into()),
        ),
        true,
    )
}

/// The premises of the element laws: the indices differ, and both elements
/// lie within one 2^64-byte span, whichever comes first.
fn under_distinct_nearby_indices(
    format: MachineIntegerType,
    width: u32,
    i: MachineOperandView<'_>,
    j: MachineOperandView<'_>,
    conclusion: Proposition,
) -> Theorem {
    let premises = [
        distinct_element_indices(format, i, j),
        spans_one_address_space(format, width, j, i, 1),
        spans_one_address_space(format, width, i, j, 1),
    ];
    Theorem::new(
        premises
            .into_iter()
            .rev()
            .fold(conclusion, |body, premise| {
                Proposition::Implies(Box::new(premise), Box::new(body))
            }),
    )
}

fn interval(
    base: &Pointer,
    width: u32,
    format: MachineIntegerType,
    start: &KernelTerm,
    end: &KernelTerm,
) -> MemoryRange {
    match format {
        MachineIntegerType::Int32 => MemoryRange::from_pointer_value(base, start, end, width),
        MachineIntegerType::UInt64 => MemoryRange::from_pointer_value_wide(base, start, end, width),
        _ => unreachable!("interval laws use int32 or uint64 bounds"),
    }
}

fn under_ordered_bounds<'a, const N: usize>(
    format: MachineIntegerType,
    bounds: [(&'a KernelTerm, &'a KernelTerm); N],
    conclusion: Proposition,
) -> Theorem {
    Theorem::new(
        bounds
            .into_iter()
            .rev()
            .fold(conclusion, |body, (left, right)| {
                Proposition::Implies(
                    Box::new(Proposition::condition_is(
                        StoredConditionTerm::machine_compare(
                            format,
                            CompareRelation::LessEqual,
                            [left, right].map(MachineOperandView::Shared),
                        ),
                        true,
                    )),
                    Box::new(body),
                )
            }),
    )
}

/// Distinct indices of one typed array describe disjoint complete elements,
/// when both lie within 2^64 bytes. Pointer offsets use exact scaled
/// coordinates; the premises rule out two that name one address.
pub fn prove_separation_elements(
    base: Pointer,
    width: u32,
    format: MachineIntegerType,
    i: MachineOperandView<'_>,
    j: MachineOperandView<'_>,
) -> Theorem {
    assert!(width > 0, "elements require a nonzero storage width");
    let (unsigned, wide) = match format {
        MachineIntegerType::Int32 => (false, false),
        MachineIntegerType::Int64 => (false, true),
        MachineIntegerType::UInt64 => (true, true),
        _ => panic!("elements indices require int32, int64, or uint64"),
    };
    crate::instrumentation::record_deterministic_work(1);
    let element = |index: MachineOperandView<'_>| {
        let address = base
            .address()
            .offset_by_typed_elements(index, width, unsigned, wide);
        Resource::Memory(MemoryRange::from_pointer_value(
            &base.clone().with_address(address),
            &KernelTerm::int32_literal(0),
            &KernelTerm::int32_literal(1),
            width,
        ))
    };
    under_distinct_nearby_indices(
        format,
        width,
        i,
        j,
        Proposition::ResourceSeparate {
            left: Box::new(element(i)),
            right: Box::new(element(j)),
        },
    )
}

/// Distinct indices of one typed array give distinct element addresses:
/// `i != j` implies `&p[i] != &p[j]`. Like [`prove_separation_elements`], the
/// addresses are the exact scaled offsets `p + i * width` and `p + j * width`,
/// under the same premises: the index disequality in the index format, and
/// both elements within one 2^64-byte span.
pub fn prove_separation_distinct_elements(
    base: Pointer,
    width: u32,
    format: MachineIntegerType,
    i: MachineOperandView<'_>,
    j: MachineOperandView<'_>,
) -> Theorem {
    assert!(
        width > 0,
        "element addresses require a nonzero storage width"
    );
    let (unsigned, wide) = match format {
        MachineIntegerType::Int32 => (false, false),
        MachineIntegerType::Int64 => (false, true),
        MachineIntegerType::UInt64 => (true, true),
        _ => panic!("element addresses require int32, int64, or uint64 indices"),
    };
    crate::instrumentation::record_deterministic_work(1);
    let address = |index: MachineOperandView<'_>| {
        base.address()
            .offset_by_typed_elements(index, width, unsigned, wide)
    };
    under_distinct_nearby_indices(
        format,
        width,
        i,
        j,
        Proposition::condition_is(
            StoredConditionTerm::address_equal(&address(i), &address(j)),
            false,
        ),
    )
}

pub fn prove_separation_restrict(
    left: Resource,
    right: Resource,
    left_part: Resource,
    right_part: Resource,
) -> Theorem {
    let premises = [
        Proposition::ResourceSeparate {
            left: Box::new(left.clone()),
            right: Box::new(right.clone()),
        },
        Proposition::ResourceContains {
            parent: Box::new(left),
            child: Box::new(left_part.clone()),
        },
        Proposition::ResourceContains {
            parent: Box::new(right),
            child: Box::new(right_part.clone()),
        },
    ];
    Theorem::new(premises.into_iter().rev().fold(
        Proposition::ResourceSeparate {
            left: Box::new(left_part),
            right: Box::new(right_part),
        },
        |body, premise| Proposition::Implies(Box::new(premise), Box::new(body)),
    ))
}

/// A nested element interval denotes a contained resource. Both ranges are
/// constructed with one base and width; no facts or memory are inspected.
pub fn prove_separation_subrange(
    base: Pointer,
    width: u32,
    format: MachineIntegerType,
    lo: &KernelTerm,
    hi: &KernelTerm,
    inner_lo: &KernelTerm,
    inner_hi: &KernelTerm,
) -> Theorem {
    assert!(matches!(
        format,
        MachineIntegerType::Int32 | MachineIntegerType::UInt64
    ));
    crate::instrumentation::record_deterministic_work(1);
    let range = |start, end| interval(&base, width, format, start, end);
    let conclusion = Proposition::ResourceContains {
        parent: Box::new(Resource::Memory(range(lo, hi))),
        child: Box::new(Resource::Memory(range(inner_lo, inner_hi))),
    };
    under_ordered_bounds(
        format,
        [(lo, inner_lo), (inner_lo, inner_hi), (inner_hi, hi)],
        conclusion,
    )
}

/// Adjacent ordered intervals cover their concatenation, and are disjoint when
/// it spans at most 2^64 bytes. Exact coordinates avoid
/// endpoint subtraction and wrapping; the constructor inspects no proof state.
pub fn prove_separation_adjacent_ranges(
    base: Pointer,
    width: u32,
    format: MachineIntegerType,
    lo: &KernelTerm,
    mid: &KernelTerm,
    hi: &KernelTerm,
    join: bool,
) -> Theorem {
    assert!(width > 0);
    assert!(matches!(
        format,
        MachineIntegerType::Int32 | MachineIntegerType::UInt64
    ));
    crate::instrumentation::record_deterministic_work(1);
    let range = |start, end| interval(&base, width, format, start, end);
    let first = Resource::Memory(range(lo, mid));
    let second = Resource::Memory(range(mid, hi));
    if join {
        let conclusion = Proposition::ResourceContains {
            parent: Box::new(Resource::star(first, second)),
            child: Box::new(Resource::Memory(range(lo, hi))),
        };
        return under_ordered_bounds(format, [(lo, mid), (mid, hi)], conclusion);
    }
    let conclusion = Proposition::Implies(
        Box::new(spans_one_address_space(
            format,
            width,
            lo.into(),
            hi.into(),
            0,
        )),
        Box::new(Proposition::ResourceSeparate {
            left: Box::new(first),
            right: Box::new(second),
        }),
    );
    under_ordered_bounds(format, [(lo, mid), (mid, hi)], conclusion)
}

// The planner and the theorem use identical descriptors. Constructing
// them alone grants no containment and consults no assumptions.
fn rebased_intervals(
    base: &Pointer,
    width: u32,
    format: MachineIntegerType,
    lo: &KernelTerm,
    hi: &KernelTerm,
) -> [MemoryRange; 2] {
    let wide = format == MachineIntegerType::UInt64;
    let zero = KernelTerm::machine_word(format, 0);
    let length = TermRewrite::machine_binary_reading(
        format,
        MachineBinaryOp::Subtract,
        hi.with_machine_observation_type(format),
        lo.with_machine_observation_type(format),
    );
    let shifted = base
        .clone()
        .with_address(
            base.address()
                .offset_by_typed_elements(lo.into(), width, wide, wide),
        );
    [
        interval(base, width, format, lo, hi),
        interval(&shifted, width, format, &zero, &length),
    ]
}

impl MemoryRange {
    /// The two descriptors in a proposed rebase at a new lower endpoint.
    /// The separate subrange and rebase theorems check all their premises.
    pub fn rebased_tail(&self, start: &crate::kernel::StoredMachineTerm) -> Option<[Self; 2]> {
        let format = self.kind().machine_format();
        if self.has_holes() || self.element_width() == 0 || start.format() != format {
            return None;
        }
        let [_, end] = self.stored_bounds();
        Some(rebased_intervals(
            &self.pointer_carrier(),
            self.element_width(),
            format,
            start.operand_root(),
            end.operand_root(),
        ))
    }
}

/// Rebase the same interval to its first element. The explicit nonnegative
/// ordered bounds make the subtraction exact in both admitted formats.
/// This constructs descriptors; it neither grants ownership nor reads facts.
pub fn prove_separation_rebase(
    base: Pointer,
    width: u32,
    format: MachineIntegerType,
    lo: &KernelTerm,
    hi: &KernelTerm,
) -> Theorem {
    assert!(width > 0);
    assert!(matches!(
        format,
        MachineIntegerType::Int32 | MachineIntegerType::UInt64
    ));
    crate::instrumentation::record_deterministic_work(1);
    let [parent, child] = rebased_intervals(&base, width, format, lo, hi);
    let conclusion = Proposition::ResourceContains {
        parent: Box::new(Resource::Memory(parent)),
        child: Box::new(Resource::Memory(child)),
    };
    let nonnegative = IntegerComparisonOperator::LessEqual.written_lookup(
        &IntegerTerm::constant_i64(0).into(),
        &MachineOperandView::Shared(lo)
            .observe(format)
            .expect("rebase admits machine integer bounds")
            .into(),
    );
    let ordered = StoredConditionTerm::machine_compare(
        format,
        CompareRelation::LessEqual,
        [lo, hi].map(MachineOperandView::Shared),
    );
    Theorem::new(
        [nonnegative, ordered]
            .into_iter()
            .rev()
            .fold(conclusion, |body, condition| {
                Proposition::Implies(
                    Box::new(Proposition::condition_is(condition, true)),
                    Box::new(body),
                )
            }),
    )
}

/// An explicitly bounded index denotes one complete element of its interval.
/// Offset construction is exact; no wrapping `i + 1` endpoint is introduced.
pub fn prove_separation_contains_element(
    base: Pointer,
    width: u32,
    format: MachineIntegerType,
    lo: &KernelTerm,
    hi: &KernelTerm,
    index: &KernelTerm,
) -> Theorem {
    assert!(width > 0);
    assert!(matches!(
        format,
        MachineIntegerType::Int32 | MachineIntegerType::UInt64
    ));
    crate::instrumentation::record_deterministic_work(1);
    let wide = format == MachineIntegerType::UInt64;
    let parent = interval(&base, width, format, lo, hi);
    let address = base
        .address()
        .offset_by_typed_elements(index.into(), width, wide, wide);
    let child = MemoryRange::from_pointer_value(
        &base.with_address(address),
        &KernelTerm::int32_literal(0),
        &KernelTerm::int32_literal(1),
        width,
    );
    let conclusion = Proposition::ResourceContains {
        parent: Box::new(Resource::Memory(parent)),
        child: Box::new(Resource::Memory(child)),
    };
    Theorem::new(
        [
            (CompareRelation::LessEqual, lo, index),
            (CompareRelation::LessThan, index, hi),
        ]
        .into_iter()
        .rev()
        .fold(conclusion, |body, (relation, left, right)| {
            Proposition::Implies(
                Box::new(Proposition::condition_is(
                    StoredConditionTerm::machine_compare(
                        format,
                        relation,
                        [left, right].map(MachineOperandView::Shared),
                    ),
                    true,
                )),
                Box::new(body),
            )
        }),
    )
}

/// Resource laws construct only the explicitly supplied proposition tree.
/// They neither inspect ownership nor discover containment paths.
pub fn prove_resource_law(name: &str, args: &[Resource]) -> Option<Theorem> {
    let contains = |a: &Resource, b: &Resource| Proposition::ResourceContains {
        parent: Box::new(a.clone()),
        child: Box::new(b.clone()),
    };
    let separate = |a: &Resource, b: &Resource| Proposition::ResourceSeparate {
        left: Box::new(a.clone()),
        right: Box::new(b.clone()),
    };
    crate::instrumentation::record_deterministic_work(1);
    let (premises, conclusion) = match (name, args) {
        ("click::separation::contains_refl", [a]) => (vec![], contains(a, a)),
        ("click::separation::contains_trans", [a, b, c]) => {
            (vec![contains(a, b), contains(b, c)], contains(a, c))
        }
        ("click::separation::contains_left", [a, b]) => {
            (vec![], contains(&Resource::star(a.clone(), b.clone()), a))
        }
        ("click::separation::contains_right", [a, b]) => {
            (vec![], contains(&Resource::star(a.clone(), b.clone()), b))
        }
        ("click::separation::separate_symm", [a, b]) => (vec![separate(a, b)], separate(b, a)),
        ("click::separation::separate_star", [a, b, c]) => (
            vec![separate(a, c), separate(b, c)],
            separate(&Resource::star(a.clone(), b.clone()), c),
        ),
        ("click::separation::separate_emp", [a]) => (vec![], separate(&Resource::Emp, a)),
        _ => return None,
    };
    Some(Theorem::new(
        premises
            .into_iter()
            .rev()
            .fold(conclusion, |body, premise| {
                Proposition::Implies(Box::new(premise), Box::new(body))
            }),
    ))
}

/// Viewability is a pure state-indexed fact, not resource ownership. SymbolicMemory
/// descriptors use the existing atom so both Surface spellings coincide.
pub(crate) fn resource_viewable(
    memory: &SymbolicMemory,
    point: crate::kernel::program_point::PathLink,
    resource: Resource,
) -> Proposition {
    match resource {
        Resource::Memory(range) => range.loadable_fact(memory, point),
        resource => Proposition::ResourceViewable {
            memory: memory.clone(),
            point,
            resource: Box::new(resource),
        },
    }
}

pub fn prove_viewable_restrict(
    memory: &SymbolicMemory,
    point: crate::kernel::program_point::PathLink,
    parent: Resource,
    child: Resource,
) -> Theorem {
    crate::instrumentation::record_deterministic_work(1);
    Theorem::new(Proposition::Implies(
        Box::new(resource_viewable(memory, point.clone(), parent.clone())),
        Box::new(Proposition::Implies(
            Box::new(Proposition::ResourceContains {
                parent: Box::new(parent),
                child: Box::new(child.clone()),
            }),
            Box::new(resource_viewable(memory, point, child)),
        )),
    ))
}

/// Pure viewability of two resources at one point gives viewability of
/// their separating conjunction. It claims nothing about disjointness: the
/// conjunction only names both regions, and each is viewable on its own.
pub fn prove_viewable_star(
    memory: &SymbolicMemory,
    point: crate::kernel::program_point::PathLink,
    left: Resource,
    right: Resource,
) -> Theorem {
    crate::instrumentation::record_deterministic_work(1);
    Theorem::new(Proposition::Implies(
        Box::new(resource_viewable(memory, point.clone(), left.clone())),
        Box::new(Proposition::Implies(
            Box::new(resource_viewable(memory, point.clone(), right.clone())),
            Box::new(resource_viewable(
                memory,
                point,
                Resource::star(left, right),
            )),
        )),
    ))
}

/// Observe the live storage named by one exact held permission. This says
/// nothing about initialization or the value stored in any cell.
pub fn observe_memory_view(state: &ExecutionState, range: &MemoryRange) -> Option<Theorem> {
    crate::instrumentation::record_deterministic_work(1);
    let resource = Resource::Memory(range.clone());
    if !state
        .resources()
        .contains_exact_representation(&ResourceFact::own(resource.clone()))
        && !state
            .resources()
            .contains_exact_representation(&ResourceFact::View(resource))
    {
        return None;
    }
    Some(Theorem::new(
        range.loadable_fact(state.memory(), state.memory_point()),
    ))
}

#[test]
fn subrange_preserves_the_three_ordered_premises_and_selected_read() {
    use crate::kernel::test_terms as t;
    let _session = crate::kernel::VerificationSession::enter();
    let point = ExecutionState::new().program_point().for_exact_read();
    let address = Address::symbolic(Variable(8_390_154));
    let base = Pointer::new(
        Address::symbolic(Variable(8_390_155)),
        ProgramType::Int32.ptr(),
    );
    for (format, kind) in [
        (MachineIntegerType::Int32, LoadKind::Int32),
        (MachineIntegerType::UInt64, LoadKind::Bits64),
    ] {
        let lo = KernelTerm::machine_word(format, 0);
        let start = t::read_root(format, point.clone(), address.clone(), kind);
        let end = t::machine_variable(format, Variable(8_390_156));
        let hi = KernelTerm::machine_word(format, 23);
        let expected = [(&lo, &start), (&start, &end), (&end, &hi)].map(|(l, r)| {
            let condition = if format == MachineIntegerType::Int32 {
                t::root_condition::signed_less_equal(l.clone(), r.clone())
            } else {
                t::root_condition::uint64_less_equal(l.clone(), r.clone())
            };
            Proposition::condition_is(condition, true)
        });
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let law = prove_separation_subrange(base.clone(), 4, format, &lo, &hi, &start, &end);
        let mut result = law.proposition();
        for premise in expected {
            let Proposition::Implies(required, body) = result else {
                panic!("missing subrange premise")
            };
            assert_eq!(required.as_ref(), &premise);
            result = body;
        }
        let Proposition::ResourceContains { parent, child } = result else {
            panic!("expected interval containment")
        };
        for (region, left, right) in [(parent, &lo, &hi), (child, &start, &end)] {
            let Resource::Memory(range) = region.as_ref() else {
                panic!("expected memory interval")
            };
            let [a, b] = range.stored_bounds();
            assert_eq!(a.operand_root(), left);
            assert_eq!(b.operand_root(), right);
            assert!(!a.has_written_output() && !b.has_written_output());
        }
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }
}

#[test]
fn rebasing_keeps_the_full_unsigned_length_and_the_shifted_base() {
    use crate::kernel::test_terms as t;
    let _session = crate::kernel::VerificationSession::enter();
    let base = Pointer::new(
        Address::symbolic(Variable(8_390_160)),
        ProgramType::Int32.ptr(),
    );
    let lo = t::uint64_literal(3);
    let hi = t::uint64_literal(u64::MAX);
    let law = prove_separation_rebase(base.clone(), 4, MachineIntegerType::UInt64, &lo, &hi);
    let Proposition::Implies(_, ordered) = law.proposition() else {
        panic!("nonnegative lower bound")
    };
    let Proposition::Implies(_, conclusion) = ordered.as_ref() else {
        panic!("ordered bounds")
    };
    let Proposition::ResourceContains { parent, child } = conclusion.as_ref() else {
        panic!("expected containment")
    };
    let Resource::Memory(range) = child.as_ref() else {
        panic!("expected a rebased range")
    };
    let source = MemoryRange::from_pointer_value_wide(&base, &t::uint64_literal(0), &hi, 4);
    let start = crate::kernel::StoredMachineTerm::from_root(lo).unwrap();
    let [tail, rebased] = source.rebased_tail(&start).unwrap();
    assert_eq!(parent.as_ref(), &Resource::Memory(tail));
    assert_eq!(&rebased, range);
    let narrow = crate::kernel::StoredMachineTerm::from_root(t::int32_literal(3)).unwrap();
    assert!(source.rebased_tail(&narrow).is_none());
    assert_eq!(range.base(), &base.address().offset_by_bytes(12));
    assert_eq!(range.kind(), RangeIndexKind::UInt64);
    let [start, end] = range.stored_bounds();
    assert_eq!(start.operand_view().uint64_constant(), Some(0));
    assert_eq!(end.operand_view().uint64_constant(), Some(u64::MAX - 3));
    assert!(!end.has_written_output());
}

#[cfg(test)]
mod scaling_tests {
    include!("../scaling_tests/kernel/separation_laws.rs");
}
