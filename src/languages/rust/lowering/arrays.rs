//! Fixed scalar arrays use ordinary automatic storage and checked aggregate
//! copies. Constructor operands are captured before any destination write.
use super::*;

/// The three element types with fixed-array operations in this frontend.
pub(super) fn supports_element(element: ProgramType) -> bool {
    matches!(
        element,
        ProgramType::UInt8 | ProgramType::UInt32 | ProgramType::Int32
    )
}

pub(super) fn pointer_type(element: ProgramType) -> Result<ProgramType, String> {
    element
        .pointer_to()
        .filter(|_| supports_element(element))
        .ok_or_else(|| "unsupported fixed array element".into())
}

pub(super) fn initialize_binding(id: &LocalBindingId, element: &Type, length: u64) -> Option<()> {
    let length = u32::try_from(length).ok()?;
    let cell = match element {
        Type::I32 => ArrayCell::Int32,
        Type::U8 => ArrayCell::UInt8,
        Type::U32 => ArrayCell::UInt32,
        _ => return None,
    };
    id.initialize_program_type(ProgramType::Array(cell, length));
    id.initialize_array_shape(&[length]);
    Some(())
}

pub(super) fn array_length(element: ProgramType, length: u64) -> Result<u32, String> {
    if !supports_element(element) {
        return Err("fixed arrays require i32, u8 or u32 elements".into());
    }
    if length > i32::MAX as u64 / u64::from(element.byte_width()) {
        return Err("fixed array storage exceeds the signed-word memory model".into());
    }
    u32::try_from(length).map_err(|_| "array length exceeds modeled storage".into())
}

/// MIR local arrays use a compact layout without per-element fields.
pub(super) fn compact_layout(element: ProgramType, length: u64) -> Result<AggregateLayout, String> {
    let count = array_length(element, length)?;
    let width = element.byte_width();
    Ok(AggregateLayout::new(count * width, width, vec![]))
}

fn array_layout(element: ProgramType, length: u64) -> Result<AggregateLayout, String> {
    let length = array_length(element, length)?;
    let width = element.byte_width();
    let fields = (0..length)
        .map(|i| AggregateField::new(i.to_string(), i * width, element))
        .collect();
    Ok(AggregateLayout::new(length * width, width, fields))
}

impl Context<'_> {
    /// Check the length before resolving the expected element type, as in
    /// a fixed-array reference initializer.
    pub(super) fn array_source(
        &mut self,
        value: &E,
        length: u64,
        expected: impl FnOnce() -> Result<ProgramType, String>,
        mismatch: &str,
    ) -> Result<(ProgramExpression, ProgramType), String> {
        let (pointer, count, element) = self.indexed_parts(value)?;
        if count != crate::kernel::program_expression::uint64_literal(length)
            || element != expected()?
        {
            return Err(mismatch.into());
        }
        Ok((pointer, element))
    }

    pub(super) fn declare_array(
        &mut self,
        name: &MirLocalId,
        element: &Type,
        length: u64,
        initializer: &E,
    ) -> Result<ProgramStatement, String> {
        let element = scalar_type(element)?.to_kernel_type();
        let layout = array_layout(element, length)?;
        self.local_arrays.insert(name.clone());
        self.arrays.insert(name.clone(), (length, element, false));
        Ok(program_seq(
            // Fresh storage supplies transferable authority for helper calls.
            program_begin_aggregate_construction(self.binding(name)?, layout),
            self.assign_array(self.array_pointer(name)?, element, length, initializer)?,
        ))
    }

    pub(super) fn assign_array(
        &mut self,
        target: ProgramExpression,
        element: ProgramType,
        length: u64,
        value: &E,
    ) -> Result<ProgramStatement, String> {
        array_length(element, length)?;
        // Record field addresses retain the record pointer's pointee type.
        // Element addressing must instead use the array's scalar stride.
        let target = reference_view(target, pointer_type(element)?, false, false);
        let source_type = indexed_element_type(element).expect("validated array element");
        let mut captures = program_skip();
        let mut values = Vec::new();
        match value {
            E::Array { elements } => {
                if elements.len() as u64 != length {
                    return Err("array constructor length disagrees with destination".into());
                }
                for e in elements {
                    let (prefix, value) = self.prepared_expr(e)?;
                    let (capture, result) = self.capture_operand(value, &source_type)?;
                    captures = program_seq(captures, program_seq(prefix, capture));
                    values.push(result);
                }
            }
            E::Repeat {
                value,
                length: count,
            } => {
                if *count != length {
                    return Err("array repeat length disagrees with destination".into());
                }
                // Rust evaluates the operand once, even for a zero count.
                let (prefix, value) = self.prepared_expr(value)?;
                let (mut capture, result) = self.capture_operand(value, &source_type)?;
                if length == 0 {
                    let ProgramStatement::StepValue { steps, .. } = &mut capture else {
                        unreachable!("operand capture is a value step");
                    };
                    steps.clear();
                } else {
                    values.resize(length as usize - 1, super::observe_operand(result.clone()));
                    values.push(result);
                }
                captures = program_seq(prefix, capture);
            }
            _ => {
                let (source, _) = self.array_source(
                    value,
                    length,
                    || Ok(element),
                    "whole-array copy disagrees with destination type",
                )?;
                if length == 0 {
                    return Ok(program_skip());
                }
                return Ok(program_copy_aggregate(
                    target,
                    source,
                    array_layout(element, length)?,
                ));
            }
        }
        let mut stores = program_skip();
        for (index, value) in values.into_iter().enumerate() {
            stores = program_seq(
                stores,
                program_typed_store(
                    crate::kernel::program_expression::add(
                        target.clone(),
                        crate::kernel::program_expression::uint64_literal(index as u64),
                    ),
                    value,
                    element,
                ),
            );
        }
        Ok(program_seq(captures, stores))
    }
}

impl Context<'_> {
    pub(super) fn assign_array_region(
        &mut self,
        target: ProgramExpression,
        element: ProgramType,
        length: u64,
        value: &E,
    ) -> Result<ProgramStatement, String> {
        let count = array_length(element, length)?;
        match value {
            E::Array { .. } => self.assign_array(target, element, length, value),
            E::Repeat {
                value,
                length: source_length,
            } => {
                if *source_length != length {
                    return Err("array repeat length disagrees with destination".into());
                }
                let value_type = indexed_element_type(element).expect("validated array element");
                let (prefix, value) = self.prepared_expr(value)?;
                let (capture, result) = self.capture_operand(value, &value_type)?;
                Ok(program_seq(
                    program_seq(prefix, capture),
                    program_write_scalar_array_region(target, result, element, count, false),
                ))
            }
            _ => {
                let (source, _) = self.array_source(
                    value,
                    length,
                    || Ok(element),
                    "array region copy disagrees with destination type",
                )?;
                Ok(program_write_scalar_array_region(
                    target, source, element, count, true,
                ))
            }
        }
    }
}
