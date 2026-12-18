//! A `ChunksExact<'_, u8>` is held as its own fields, as `core` declares
//! them: `v`, the chunks still to come, `rem`, the elements they leave over,
//! and `chunk_size`. Each slice is one wide value
//! (`design/rust-slice-values.md`, step 4c). A proof reads these fields as
//! `iter.v`, `iter.rem` and `iter.chunk_size`, and a slice's data pointer
//! and count as `iter.v.as_ptr()` and `iter.v.len()`.
use super::*;
use crate::kernel::program_expression::variable;
use crate::languages::interface::ChunkIteratorFields;

/// The data pointer of the slice `slice` holds.
fn data(slice: &BindingName) -> ProgramExpression {
    ProgramExpression::SliceData(Box::new(variable(slice)))
}

/// The count of the slice `slice` holds.
fn count(slice: &BindingName) -> ProgramExpression {
    ProgramExpression::SliceLength(Box::new(variable(slice)))
}

impl ChunkIteratorFields {
    /// `v = &v[chunk_size..]`, the back of `core`'s `v.split_at(chunk_size)`.
    fn advance(&self) -> ProgramStatement {
        use crate::kernel::program_expression::{add, subtract};
        program_assign(
            self.remaining.clone(),
            ProgramExpression::SliceFromRawParts {
                data: Box::new(add(data(&self.remaining), variable(&self.size))),
                count: Box::new(subtract(count(&self.remaining), variable(&self.size))),
            },
        )
    }

    /// The front of `core`'s `v.split_at(chunk_size)`, the chunk `next`
    /// yields.
    fn chunk(&self) -> ProgramExpression {
        ProgramExpression::SliceFromRawParts {
            data: Box::new(data(&self.remaining)),
            count: Box::new(variable(&self.size)),
        }
    }

    fn has_next(&self) -> ProgramExpression {
        crate::kernel::program_expression::less_equal(variable(&self.size), count(&self.remaining))
    }
}

/// The tag and payload storage of `Option<&[u8]>` returned by `next`; the
/// payload is one wide slice value.
pub(super) struct ChunkOptionFields {
    pub(super) tag: BindingName,
    pub(super) slice: BindingName,
}

impl Context<'_> {
    pub(super) fn chunk_iterator(&self, name: &MirLocalId) -> Result<&ChunkIteratorFields, String> {
        self.mir_chunk_iterators
            .get(name)
            .ok_or_else(|| "unknown Rust chunk iterator".into())
    }

    pub(super) fn chunk_option(&self, name: &MirLocalId) -> Result<&ChunkOptionFields, String> {
        self.chunk_options
            .get(name)
            .ok_or_else(|| "unknown chunk Option".into())
    }

    pub(super) fn chunk_storage(
        &mut self,
        name: &MirLocalId,
        option: bool,
        owner: &LocalFunctionId,
        ordinal: u32,
    ) -> Result<ProgramStatement, String> {
        if !self.locals.insert(name.clone()) {
            return Err("chunk state identity collision".into());
        }
        if !option {
            let [remaining, remainder, size] =
                LocalBindingId::chunk_iterator_fields(owner.clone(), ordinal, BYTE_SLICE)
                    .map(BindingName::from);
            let fields = ChunkIteratorFields {
                remaining,
                remainder,
                size,
            };
            let mut result = program_skip();
            for binding in fields.bindings() {
                let ty = binding.program_type().expect("chunk field type");
                result = program_seq(
                    result,
                    program_declare_with_all_qualifiers(
                        binding.clone(),
                        ty,
                        false,
                        false,
                        false,
                        ty.is_pointer() || ty.is_slice_pointer(),
                    ),
                );
            }
            self.mir_chunk_iterators.insert(name.clone(), fields);
            return Ok(result);
        }

        let tag = BindingName::from(LocalBindingId::iterator_option_tag(owner, ordinal));
        let slice = BindingName::from(LocalBindingId::iterator_option_slice(
            owner, ordinal, BYTE_SLICE,
        ));
        let mut result = program_skip();
        for binding in [&tag, &slice] {
            let ty = binding.program_type().expect("chunk Option field type");
            result = program_seq(
                result,
                program_declare_with_all_qualifiers(
                    binding.clone(),
                    ty,
                    false,
                    false,
                    false,
                    ty.is_pointer() || ty.is_slice_pointer(),
                ),
            );
        }
        result = program_seq(
            result,
            program_assign(
                tag.clone(),
                crate::kernel::program_expression::int32_literal(0),
            ),
        );
        self.chunk_options
            .insert(name.clone(), ChunkOptionFields { tag, slice });
        Ok(result)
    }

    /// `slice.chunks_exact(size)`, as `core` builds it: it panics on a zero
    /// size, then `v` is the first `len - len % size` elements and `rem` the
    /// rest, the two halves of `slice.split_at(len - len % size)`.
    pub(super) fn chunk_initialize_mir(
        &mut self,
        iterator: &MirLocalId,
        slice: &E,
        size: &E,
    ) -> Result<ProgramStatement, String> {
        if !self.shared_byte_slice(slice) {
            return Err("chunks_exact requires a shared byte-slice local".into());
        }
        let fields = self.chunk_iterator(iterator)?.clone();
        // The slice is a local, so its parts are its own locals, read
        // before anything here writes.
        let (pointer, length) = self.slice_parts(slice)?;
        let (size_prefix, size) = self.prepared_expr(size)?;
        use crate::kernel::program_expression::{
            add, not_equal, remainder, subtract, uint64_literal,
        };
        let mut result = size_prefix;
        for statement in [
            program_assign(fields.size.clone(), size),
            program_labeled_assert(
                not_equal(variable(&fields.size), uint64_literal(0)),
                "Rust chunks_exact panic check",
            ),
            program_assign(
                fields.remaining.clone(),
                slice_value(
                    pointer.clone(),
                    ProgramType::UInt8Pointer,
                    subtract(
                        length.clone(),
                        remainder(length.clone(), variable(&fields.size)),
                    ),
                    true,
                ),
            ),
            program_assign(
                fields.remainder.clone(),
                slice_value(
                    add(pointer, count(&fields.remaining)),
                    ProgramType::UInt8Pointer,
                    remainder(length, variable(&fields.size)),
                    true,
                ),
            ),
        ] {
            result = program_seq(result, statement);
        }
        Ok(result)
    }

    pub(super) fn chunk_move(
        &mut self,
        target: &MirLocalId,
        source: &MirLocalId,
    ) -> Result<ProgramStatement, String> {
        let target_fields = self.mir_chunk_iterators.get(target);
        let source_fields = self.mir_chunk_iterators.get(source);
        if let (Some(destination), Some(origin)) = (target_fields, source_fields)
            && target != source
        {
            let mut result = program_skip();
            for (target, source) in destination.bindings().into_iter().zip(origin.bindings()) {
                result = program_seq(result, program_assign(target.clone(), variable(source)));
            }
            return Ok(result);
        }
        Err("invalid chunk move".into())
    }

    /// Whether the remaining slice contains a full chunk.
    pub(super) fn chunk_has_next(
        &self,
        iterator: &MirLocalId,
    ) -> Result<ProgramExpression, String> {
        Ok(self.chunk_iterator(iterator)?.has_next())
    }

    /// `next()`, as `core` runs it: `v.split_at(chunk_size)`, keeping the
    /// back as `v` and returning the front.
    /// `next` of a chunk iterator: the `Option` built in `option`, or, once
    /// the loop reads only its chunk, the chunk assigned to the slice local
    /// `payload`. When the `for` header's test decided whether it yields
    /// (`taken`), only that arm runs; the arm that does not yield is nothing.
    pub(super) fn chunk_next(
        &mut self,
        iterator: &MirLocalId,
        option: Option<&MirLocalId>,
        payload: Option<&MirLocalId>,
        taken: Option<bool>,
    ) -> Result<ProgramStatement, String> {
        use crate::kernel::program_expression::int32_literal;
        let Some(option) = option else {
            let fields = self.chunk_iterator(iterator)?;
            if taken == Some(false) {
                return Ok(program_skip());
            }
            let mut some = program_skip();
            if let Some(payload) = payload {
                let Some(constant) = self.slices.get(payload).copied() else {
                    return Err("chunk payload requires a byte-slice local".into());
                };
                some = program_assign(
                    self.binding(payload)?,
                    slice_value(
                        data(&fields.remaining),
                        ProgramType::UInt8Pointer,
                        variable(&fields.size),
                        constant,
                    ),
                );
            }
            let some = program_seq(some, fields.advance());
            return Ok(match taken {
                Some(_) => some,
                None => program_if(fields.has_next(), some, program_skip()),
            });
        };
        let option = self.chunk_option(option)?;
        let fields = self.chunk_iterator(iterator)?;
        let mut some = program_assign(option.tag.clone(), int32_literal(1));
        for statement in [
            program_assign(option.slice.clone(), fields.chunk()),
            fields.advance(),
        ] {
            some = program_seq(some, statement);
        }
        Ok(program_if(
            fields.has_next(),
            some,
            program_assign(option.tag.clone(), int32_literal(0)),
        ))
    }

    pub(super) fn chunk_slice_checks(&self, value: &E) -> Result<ProgramStatement, String> {
        match value {
            E::ChunkOptionSlice { option } => {
                Ok(program_assert(crate::kernel::program_expression::equal(
                    variable(&self.chunk_option(option)?.tag),
                    crate::kernel::program_expression::int32_literal(1),
                )))
            }
            _ => Ok(program_skip()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::languages::rust::schema::Place;

    #[test]
    fn chunk_iterator_fields_are_distinct_from_source_locals() {
        let mut export = crate::languages::rust::charon::decode(
            include_bytes!(
                "../../../../design/charon-trial/chunks/.click/captures/chunks/chunks.rs.ullbc"
            ),
            "chunks.rs",
            include_bytes!("../../../../design/charon-trial/chunks/chunks.rs"),
        )
        .unwrap();
        let function = export
            .functions
            .iter_mut()
            .find(|f| f.name == "walk")
            .unwrap();
        let mir = function.mir.as_mut().unwrap();
        let iterator = mir
            .locals
            .iter()
            .find(|local| local.value_type == Type::ChunkIterator)
            .unwrap();
        let colliding = ["v", "rem", "chunk_size"].map(|field| Place {
            name: format!("{}_{field}", iterator.name).into(),
            value_type: Type::Usize,
            span: iterator.span.clone(),
        });
        mir.locals.extend(colliding);
        super::super::lower(&export).unwrap();
    }
}
