//! Trusted separation rules. Constructors retain exactly the written premises;
//! they do not search the fact store or inspect memory history.
use super::prelude::*;
use crate::kernel::proof::term_rewrite::TermRewrite;

fn distinct_indices(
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

fn interval(
    base: &Pointer,
    width: u32,
    format: MachineIntegerType,
    start: MachineOperandView<'_>,
    end: MachineOperandView<'_>,
) -> MemoryRange {
    match format {
        MachineIntegerType::Int32 => MemoryRange::from_pointer_value(base, start, end, width),
        MachineIntegerType::UInt64 => MemoryRange::from_pointer_value_wide(base, start, end, width),
        _ => unreachable!("interval laws use int32 or uint64 bounds"),
    }
}

fn under_ordered_bounds<'a, const N: usize>(
    format: MachineIntegerType,
    bounds: [(MachineOperandView<'a>, MachineOperandView<'a>); N],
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
                            [left, right],
                        ),
                        true,
                    )),
                    Box::new(body),
                )
            }),
    )
}

/// Distinct indices of one typed array describe disjoint complete elements.
/// Pointer offsets use exact scaled coordinates, not modular byte arithmetic.
pub(crate) fn prove_separation_elements(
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
            MachineOperandView::Shared(&KernelTerm::int32_literal(0)),
            MachineOperandView::Shared(&KernelTerm::int32_literal(1)),
            width,
        ))
    };
    Theorem::new(Proposition::Implies(
        Box::new(distinct_indices(format, i, j)),
        Box::new(Proposition::ResourceSeparate {
            left: Box::new(element(i)),
            right: Box::new(element(j)),
        }),
    ))
}

/// Distinct indices of one typed array give distinct element addresses:
/// `i != j` implies `&p[i] != &p[j]`. Like [`prove_separation_elements`], the
/// addresses are the exact scaled offsets `p + i * width` and `p + j * width`,
/// which are equal exactly when the indices are (memory resolution reads
/// scaled offsets the same way), and the premise is the index disequality in
/// the index format.
pub(crate) fn prove_separation_distinct_elements(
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
    Theorem::new(Proposition::Implies(
        Box::new(distinct_indices(format, i, j)),
        Box::new(Proposition::condition_is(
            StoredConditionTerm::address_equal(&address(i), &address(j)),
            false,
        )),
    ))
}

pub(crate) fn prove_separation_restrict(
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
pub(crate) fn prove_separation_subrange(
    base: Pointer,
    width: u32,
    format: MachineIntegerType,
    lo: MachineOperandView<'_>,
    hi: MachineOperandView<'_>,
    inner_lo: MachineOperandView<'_>,
    inner_hi: MachineOperandView<'_>,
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

/// Adjacent ordered intervals are disjoint and cover their concatenation. Exact coordinates avoid
/// endpoint subtraction and wrapping; the constructor inspects no proof state.
pub(crate) fn prove_separation_adjacent_ranges(
    base: Pointer,
    width: u32,
    format: MachineIntegerType,
    lo: MachineOperandView<'_>,
    mid: MachineOperandView<'_>,
    hi: MachineOperandView<'_>,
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
    let conclusion = if join {
        Proposition::ResourceContains {
            parent: Box::new(Resource::star(first, second)),
            child: Box::new(Resource::Memory(range(lo, hi))),
        }
    } else {
        Proposition::ResourceSeparate {
            left: Box::new(first),
            right: Box::new(second),
        }
    };
    under_ordered_bounds(format, [(lo, mid), (mid, hi)], conclusion)
}

/// Rebase the same interval to its first element. The explicit nonnegative
/// ordered bounds make the subtraction exact in both admitted formats.
/// This constructs descriptors; it neither grants ownership nor reads facts.
pub(crate) fn prove_separation_rebase(
    base: Pointer,
    width: u32,
    format: MachineIntegerType,
    lo: MachineOperandView<'_>,
    hi: MachineOperandView<'_>,
) -> Theorem {
    assert!(width > 0);
    assert!(matches!(
        format,
        MachineIntegerType::Int32 | MachineIntegerType::UInt64
    ));
    crate::instrumentation::record_deterministic_work(1);
    let wide = format == MachineIntegerType::UInt64;
    let zero = KernelTerm::machine_word(format, 0);
    let length = TermRewrite::machine_binary_reading(
        format,
        MachineBinaryOp::Subtract,
        KernelTerm::retained_machine_operand(format, hi),
        KernelTerm::retained_machine_operand(format, lo),
    );
    let shifted = base.clone().with_address(
        base.address()
            .offset_by_typed_elements(lo, width, wide, wide),
    );
    let conclusion = Proposition::ResourceContains {
        parent: Box::new(Resource::Memory(interval(&base, width, format, lo, hi))),
        child: Box::new(Resource::Memory(interval(
            &shifted,
            width,
            format,
            MachineOperandView::Shared(&zero),
            MachineOperandView::Shared(&length),
        ))),
    };
    let nonnegative = IntegerComparisonOperator::LessEqual.written_lookup(
        &IntegerTerm::constant_i64(0).into(),
        &lo.observe(format)
            .expect("rebase admits machine integer bounds")
            .into(),
    );
    let ordered =
        StoredConditionTerm::machine_compare(format, CompareRelation::LessEqual, [lo, hi]);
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
pub(crate) fn prove_separation_contains_element(
    base: Pointer,
    width: u32,
    format: MachineIntegerType,
    lo: MachineOperandView<'_>,
    hi: MachineOperandView<'_>,
    index: MachineOperandView<'_>,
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
        .offset_by_typed_elements(index, width, wide, wide);
    let child = MemoryRange::from_pointer_value(
        &base.with_address(address),
        MachineOperandView::Shared(&KernelTerm::int32_literal(0)),
        MachineOperandView::Shared(&KernelTerm::int32_literal(1)),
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
                    StoredConditionTerm::machine_compare(format, relation, [left, right]),
                    true,
                )),
                Box::new(body),
            )
        }),
    )
}

/// Resource laws construct only the explicitly supplied proposition tree.
/// They neither inspect ownership nor discover containment paths.
pub(crate) fn prove_resource_law(name: &str, args: &[Resource]) -> Option<Theorem> {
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

pub(crate) fn prove_viewable_restrict(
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
pub(crate) fn prove_viewable_star(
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
pub(crate) fn observe_memory_view(state: &ExecutionState, range: &MemoryRange) -> Option<Theorem> {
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
        ProgramType::Int32Pointer,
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
        let law = prove_separation_subrange(
            base.clone(),
            4,
            format,
            t::view(&lo),
            t::view(&hi),
            t::view(&start),
            t::view(&end),
        );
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
        ProgramType::Int32Pointer,
    );
    let lo = t::uint64_literal(3);
    let hi = t::uint64_literal(u64::MAX);
    let law = prove_separation_rebase(
        base.clone(),
        4,
        MachineIntegerType::UInt64,
        t::view(&lo),
        t::view(&hi),
    );
    let Proposition::Implies(_, ordered) = law.proposition() else {
        panic!("nonnegative lower bound")
    };
    let Proposition::Implies(_, conclusion) = ordered.as_ref() else {
        panic!("ordered bounds")
    };
    let Proposition::ResourceContains { child, .. } = conclusion.as_ref() else {
        panic!("expected containment")
    };
    let Resource::Memory(range) = child.as_ref() else {
        panic!("expected a rebased range")
    };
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
