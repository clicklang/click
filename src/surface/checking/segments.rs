use super::*;
use crate::kernel::binary_term;
use crate::kernel::{OffsetTree as _, OffsetView};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct EvaluatedContractSegment {
    pub(in crate::surface) source: ContractSegment,
    pub(in crate::surface) range: MemoryRange,
}

impl EvaluatedContractSegment {
    /// The materialized cell-run seed reads literal element bounds. A signed
    /// bound is read as signed: a negative one names elements before the
    /// base, which the seed does not materialize, so the segment takes the
    /// symbolic path. The end may be either 32-bit literal spelling.
    pub(in crate::surface) fn written_seed_bounds(&self) -> Option<(u32, u32)> {
        let (start, end) = self.range.retained_bounds();
        let (crate::kernel::MachineIntegerType::Int32, start) = start
            .operand_view()
            .written_input_view()
            .written_literal_bits()?
        else {
            return None;
        };
        let start = u32::try_from(start as u32 as i32).ok()?;
        let end = match end
            .operand_view()
            .written_input_view()
            .written_literal_bits()?
        {
            (crate::kernel::MachineIntegerType::Int32, bits) => {
                u32::try_from(bits as u32 as i32).ok()?
            }
            (crate::kernel::MachineIntegerType::UInt32, bits) => bits as u32,
            _ => return None,
        };
        Some((start, end))
    }

    pub(in crate::surface) fn written_start_pointer(&self) -> Address {
        let start = self
            .range
            .retained_bounds()
            .0
            .operand_view()
            .written_input_view();
        if start.written_word32() == Some(0) {
            return self.range.base().clone();
        }
        offset_pointer_by_elements(
            self.range.base().clone(),
            start.written_predicate_operand().into_owned(),
            self.range.element_width(),
        )
    }
}

pub(in crate::surface) fn evaluate_requirement_segment(
    parameter_binding: ParameterBinding<'_>,
    entry_state: &ExecutionState,
    segment: &ContractSegment,
) -> Result<EvaluatedContractSegment, String> {
    if segment.state != ContractSegmentState::Current {
        return Err(
            "requirement segments are entry-state references; `old(...)` is not supported here"
                .to_string(),
        );
    }
    // A segment reads only the parameters it names.
    let parameter_values = parameter_values_named(
        parameter_binding,
        &crate::surface::lowering::contract_segment_referenced_names(segment),
    )
    .map_err(|error| error.message)?;
    let array_refs = array_refs_for_values(
        parameter_binding,
        &parameter_values,
        &entry_state.program_point(),
    );
    evaluate_segment_bounds(
        segment,
        &PureFactContext::new(),
        ContractEnvironment::new(&parameter_values, &array_refs).with_parameters(parameter_binding),
        entry_state,
        segment_cell_width(segment).map_err(|error| error.message)?,
    )
}

/// A requirement segment's base pointer alone, for a segment whose bounds
/// need not be `int32`.
pub(in crate::surface) fn evaluate_requirement_segment_base(
    parameter_binding: ParameterBinding<'_>,
    entry_state: &ExecutionState,
    segment: &ContractSegment,
) -> Result<Address, String> {
    let parameter_values = parameter_values_named(
        parameter_binding,
        &crate::surface::lowering::contract_segment_referenced_names(segment),
    )
    .map_err(|error| error.message)?;
    let array_refs = array_refs_for_values(
        parameter_binding,
        &parameter_values,
        &entry_state.program_point(),
    );
    let value = crate::surface::proof::evaluate_program_expression_through_kernel(
        &segment.base,
        &PureFactContext::new(),
        ContractEnvironment::new(&parameter_values, &array_refs).with_parameters(parameter_binding),
        entry_state,
        None,
    )?;
    let Some(base) = value.pointer() else {
        return Err("segment base did not evaluate to a pointer".to_string());
    };
    Ok(base.address().clone())
}

/// A segment's base, start, and end, each evaluated by the kernel at
/// `state` as the C fragment it is.
pub(in crate::surface) fn evaluate_segment_bounds(
    segment: &ContractSegment,
    assumptions: &PureFactContext,
    contract_environment: ContractEnvironment<'_>,
    state: &ExecutionState,
    element_width: u32,
) -> Result<EvaluatedContractSegment, String> {
    let evaluate = |expression: &ProgramExpression| {
        crate::surface::proof::evaluate_program_expression_through_kernel(
            expression,
            assumptions,
            contract_environment,
            state,
            None,
        )
    };
    let value = evaluate(&segment.base)?;
    let Some(base) = value.pointer() else {
        return Err("segment base did not evaluate to a pointer".to_string());
    };
    let bound = |expression, role| {
        let value = evaluate(expression)?;
        if matches!(
            value.written_machine(),
            Some((crate::kernel::MachineIntegerType::Int32, _))
        ) {
            Ok(value)
        } else {
            Err(format!("segment {role} did not evaluate to int32"))
        }
    };
    let range = MemoryRange::from_retained_address_bounds(
        base.address().clone(),
        bound(&segment.start, "start")?,
        bound(&segment.end, "end")?,
        element_width,
    )
    .expect("two checked int32 bounds");
    Ok(EvaluatedContractSegment {
        source: segment.clone(),
        range,
    })
}

pub(in crate::surface) fn segment_contains_pointer(
    segment: &EvaluatedContractSegment,
    pointer: &Address,
    assumptions: &PureFactContext,
) -> bool {
    let Some(index) = pointer_element_index_from_base_with_width(
        pointer,
        segment.range.base(),
        segment.range.element_width(),
        assumptions,
    ) else {
        return false;
    };
    let (start, end) = segment.range.retained_bounds();
    crate::kernel::search::ProofSearch::proves(
        assumptions,
        &Proposition::condition_is(
            StoredConditionTerm::signed_word32_comparison_views(
                crate::kernel::CompareRelation::LessEqual,
                start.operand_view(),
                (&index).into(),
            ),
            true,
        ),
    ) && crate::kernel::search::ProofSearch::proves(
        assumptions,
        &Proposition::condition_is(
            StoredConditionTerm::signed_word32_comparison_views(
                crate::kernel::CompareRelation::LessThan,
                (&index).into(),
                end.operand_view(),
            ),
            true,
        ),
    )
}
#[cfg(test)]
pub(in crate::surface) fn pointer_element_index_from_base(
    pointer: &Address,
    base: &Address,
    assumptions: &PureFactContext,
) -> Option<OldMachineTerm> {
    pointer_element_index_from_base_with_width(pointer, base, 4, assumptions)
}

fn pointer_element_index_from_base_with_width(
    pointer: &Address,
    base: &Address,
    element_width: u32,
    assumptions: &PureFactContext,
) -> Option<OldMachineTerm> {
    if pointer.base != base.base {
        return None;
    }

    if pointer.offset == base.offset
        || pointer_offsets_equal_for_effect(&pointer.offset, &base.offset, assumptions)
    {
        return Some(OldMachineTerm::constant(0));
    }

    if matches!(base.offset.view(), OffsetView::Constant(0)) {
        return element_index_from_pointer_offset(&pointer.offset, element_width);
    }

    match pointer.offset.view() {
        OffsetView::Add(left, right)
            if left == &base.offset
                || pointer_offsets_equal_for_effect(left, &base.offset, assumptions) =>
        {
            element_index_from_pointer_offset(right, element_width)
        }
        OffsetView::Add(left, right)
            if right == &base.offset
                || pointer_offsets_equal_for_effect(right, &base.offset, assumptions) =>
        {
            element_index_from_pointer_offset(left, element_width)
        }
        _ => {
            if let (Some(pointer_index), Some(base_index)) = (
                element_index_from_pointer_offset(&pointer.offset, element_width),
                element_index_from_pointer_offset(&base.offset, element_width),
            ) {
                Some(bitvector_index_relative_to_base(pointer_index, base_index))
            } else {
                None
            }
        }
    }
}

fn pointer_offsets_equal_for_effect(
    left: &AddressOffset,
    right: &AddressOffset,
    assumptions: &PureFactContext,
) -> bool {
    program_pointer_offsets_proven_equal_for_effect(left, right, assumptions)
}

fn element_index_from_pointer_offset(
    offset: &AddressOffset,
    element_width: u32,
) -> Option<OldMachineTerm> {
    if element_width == 0 {
        return None;
    }
    match offset.view() {
        OffsetView::Constant(offset) if offset % i64::from(element_width) == 0 => {
            let index = offset / i64::from(element_width);
            (i32::MIN as i64..=i32::MAX as i64)
                .contains(&index)
                .then_some(OldMachineTerm::constant((index as i32) as u32))
        }
        OffsetView::Int32Scaled { index, byte_width } if byte_width == i64::from(element_width) => {
            Some(index.structural_value().clone())
        }
        OffsetView::Int64Scaled {
            index, byte_width, ..
        } if byte_width == i64::from(element_width) => Some(index.structural_value().clone()),
        OffsetView::Add(left, right) if matches!(left.view(), OffsetView::Constant(0)) => {
            element_index_from_pointer_offset(right, element_width)
        }
        OffsetView::Add(left, right) if matches!(right.view(), OffsetView::Constant(0)) => {
            element_index_from_pointer_offset(left, element_width)
        }
        OffsetView::Add(left, right) => Some(bitvector32_add(
            element_index_from_pointer_offset(left, element_width)?,
            element_index_from_pointer_offset(right, element_width)?,
        )),
        _ => None,
    }
}
fn bitvector_index_relative_to_base(
    pointer_index: OldMachineTerm,
    base_index: OldMachineTerm,
) -> OldMachineTerm {
    if pointer_index == base_index {
        return OldMachineTerm::constant(0);
    }
    if let binary_term!(Int32, Add, left, right) = &pointer_index {
        if left.as_ref() == &base_index {
            return right.as_ref().clone();
        }
        if right.as_ref() == &base_index {
            return left.as_ref().clone();
        }
    }
    bitvector32_subtract(pointer_index, base_index)
}
