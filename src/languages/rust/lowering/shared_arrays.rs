//! A shared slice iterator, `core::slice::Iter<'_, T>`, is held as the slice
//! it still covers, what `iter.as_slice()` returns: one wide value
//! (`design/rust-slice-values.md`, step 4b), whose data pointer a proof
//! reads as `iter.as_slice().as_ptr()` and whose count as `iter.len()`.
//! `core`'s iterator holds the same slice as a start and an end pointer.
//! `next` yields the element at the cursor and moves the slice on by one,
//! as `core`'s does.
use super::*;
use crate::languages::interface::SliceIteratorFields;

/// The data pointer of the slice the iterator `fields` still covers.
pub(super) fn cursor(fields: &SliceIteratorFields) -> ProgramExpression {
    ProgramExpression::SliceData(Box::new(crate::kernel::program_expression::variable(
        fields.slice.clone(),
    )))
}

/// The count of the slice the iterator `fields` still covers.
fn remaining(fields: &SliceIteratorFields) -> ProgramExpression {
    ProgramExpression::SliceLength(Box::new(crate::kernel::program_expression::variable(
        fields.slice.clone(),
    )))
}

impl SliceIteratorFields {
    fn slice_type(&self) -> ProgramType {
        self.slice
            .program_type()
            .expect("typed slice iterator field")
    }

    pub(super) fn element(&self) -> ProgramType {
        self.slice_type()
            .slice_element()
            .expect("wide slice iterator field")
    }
}

pub(super) struct SliceIteratorOptionStorage {
    pub(super) tag: BindingName,
    pub(super) pointer: BindingName,
}

impl SliceIteratorOptionStorage {
    fn pointer_type(&self) -> ProgramType {
        self.pointer
            .program_type()
            .expect("typed iterator option field")
    }
}

/// Move the iterator on by one element: the slice after its first.
pub(super) fn advance(fields: &SliceIteratorFields) -> ProgramStatement {
    use crate::kernel::program_expression::{add, subtract, uint64_literal};
    program_assign(
        fields.slice.clone(),
        ProgramExpression::SliceFromRawParts {
            data: Box::new(add(cursor(fields), uint64_literal(1))),
            count: Box::new(subtract(remaining(fields), uint64_literal(1))),
        },
    )
}

impl Context<'_> {
    /// `name = value` for a local `next` binds, as `assign` assigns a local:
    /// stored to its object when it is memory-backed.
    pub(super) fn bind_local(
        &mut self,
        name: &MirLocalId,
        value: ProgramExpression,
    ) -> Result<ProgramStatement, String> {
        if !self.locals.contains(name) {
            return Err(format!("unknown Rust local `{name}`"));
        }
        Ok(match self.memory_values.get(name).copied() {
            Some(value_type) => program_typed_store(
                self.address(&E::Local { name: name.clone() })?,
                value,
                value_type,
            ),
            None => program_assign(self.binding(name)?, value),
        })
    }

    pub(super) fn shared_array_iterator(
        &self,
        name: &MirLocalId,
    ) -> Result<&SliceIteratorFields, String> {
        self.shared_array_iterators
            .get(name)
            .ok_or_else(|| "unknown shared iterator".into())
    }

    pub(super) fn shared_array_option(
        &self,
        name: &MirLocalId,
    ) -> Result<&SliceIteratorOptionStorage, String> {
        self.shared_array_options
            .get(name)
            .ok_or_else(|| "unknown shared iterator Option".into())
    }

    pub(super) fn shared_array_storage(
        &mut self,
        name: &MirLocalId,
        element: &Type,
        option: bool,
        owner: &LocalFunctionId,
        ordinal: u32,
    ) -> Result<ProgramStatement, String> {
        if !element.is_integer() {
            return Err("shared array iterator requires an integer element".into());
        }
        let element = scalar_type(element)?.to_kernel_type();
        if !self.locals.insert(name.clone()) {
            return Err("shared iterator state identity collision".into());
        }
        if !option {
            let slice_type = element.slice().ptr();
            let slice = BindingName::from(LocalBindingId::slice_iterator_slice(
                owner.clone(),
                ordinal,
                slice_type,
            ));
            self.shared_array_iterators.insert(
                name.clone(),
                SliceIteratorFields {
                    slice: slice.clone(),
                },
            );
            return Ok(program_declare_with_all_qualifiers(
                slice, slice_type, false, false, false, true,
            ));
        }

        let pointer_type = element.ptr();
        let [tag, pointer] = LocalBindingId::iterator_option_fields(owner, ordinal, pointer_type)
            .map(BindingName::from);
        let result = program_seq(
            program_seq(
                program_declare(tag.clone(), ProgramType::Int32),
                program_assign(
                    tag.clone(),
                    crate::kernel::program_expression::int32_literal(0),
                ),
            ),
            program_declare_with_all_qualifiers(
                pointer.clone(),
                pointer_type,
                false,
                false,
                false,
                true,
            ),
        );
        self.shared_array_options
            .insert(name.clone(), SliceIteratorOptionStorage { tag, pointer });
        Ok(result)
    }

    /// `source.iter()`: the iterator covers the whole slice.
    pub(super) fn shared_array_initialize(
        &mut self,
        target: &MirLocalId,
        source: &E,
    ) -> Result<ProgramStatement, String> {
        let fields = self.shared_array_iterator(target)?.clone();
        let ty = fields.slice_type();
        let value = match self.indexed_source(source)? {
            IndexedSource::Slice(value, actual) if actual == ty => {
                reference_view(value, ty, false, true)
            }
            IndexedSource::Array {
                pointer,
                length,
                element,
            } if element == fields.element() => slice_value(
                pointer,
                element.ptr(),
                crate::kernel::program_expression::uint64_literal(length),
                true,
            ),
            _ => return Err("shared array iterator source element mismatch".into()),
        };
        Ok(program_assign(fields.slice, value))
    }

    /// Whether `next` yields: the slice it covers is not empty.
    pub(super) fn shared_array_has_next(
        &self,
        iterator: &MirLocalId,
    ) -> Result<ProgramExpression, String> {
        Ok(crate::kernel::program_expression::less_than(
            crate::kernel::program_expression::uint64_literal(0),
            remaining(self.shared_array_iterator(iterator)?),
        ))
    }

    pub(super) fn shared_array_move(
        &mut self,
        target: &MirLocalId,
        source: &MirLocalId,
    ) -> Result<ProgramStatement, String> {
        use crate::kernel::program_expression::variable;
        let target_fields = self.shared_array_iterators.get(target);
        let source_fields = self.shared_array_iterators.get(source);
        if let (Some(destination), Some(origin)) = (target_fields, source_fields)
            && target != source
            && destination.slice_type() == origin.slice_type()
        {
            return Ok(program_assign(
                destination.slice.clone(),
                variable(origin.slice.clone()),
            ));
        }
        Err("invalid shared iterator move".into())
    }

    /// `next` of a slice iterator: the `Option` built in `option`, or, once
    /// the loop reads only its element, bind the address or copied integer
    /// to the typed `payload`. When the `for` header's test decided whether it yields
    /// (`taken`), only that arm runs; the arm that does not yield is nothing.
    pub(super) fn shared_array_next(
        &mut self,
        iterator: &MirLocalId,
        option: Option<&MirLocalId>,
        payload: Option<(&MirLocalId, &Type)>,
        taken: Option<bool>,
    ) -> Result<ProgramStatement, String> {
        match (option, payload) {
            (Some(option), None) => self.shared_array_next_with(iterator, option, program_skip()),
            (None, Some((payload, payload_type))) => {
                let fields = self.shared_array_iterator(iterator)?.clone();
                let element = fields.element();
                if taken == Some(false) {
                    return Ok(program_skip());
                }
                let value =
                    self.shared_array_yielded_value(cursor(&fields), element, payload_type)?;
                let bind = self.bind_local(payload, value)?;
                let some = program_seq(bind, advance(&fields));
                Ok(match taken {
                    Some(_) => some,
                    None => program_if(self.shared_array_has_next(iterator)?, some, program_skip()),
                })
            }
            // When nothing reads the result, only a yielding arm moves on.
            (None, None) if taken.is_some() => {
                let fields = self.shared_array_iterator(iterator)?;
                Ok(if taken == Some(true) {
                    advance(fields)
                } else {
                    program_skip()
                })
            }
            _ => Err("Rust slice next binds neither its Option nor its element".into()),
        }
    }

    /// The current element's reference, or its value for a copied pattern.
    pub(super) fn shared_array_yielded_value(
        &mut self,
        pointer: ProgramExpression,
        element: ProgramType,
        payload_type: &Type,
    ) -> Result<ProgramExpression, String> {
        match payload_type {
            Type::Reference {
                mutable: false,
                pointee,
            } if scalar_type(pointee)?.to_kernel_type() == element => Ok(pointer),
            ty if ty.is_integer() && scalar_type(ty)?.to_kernel_type() == element => {
                self.load_with_source(pointer, |_| Ok(element), None)
            }
            _ => Err("Rust slice iterator payload type mismatch".into()),
        }
    }

    /// What the `Some` of `option` holds, `(option as Some).0`, once its tag
    /// is checked: the element's reference, or an enumeration's tuple of
    /// the index and that reference, `(usize, &T)`.
    pub(super) fn shared_array_option_element(
        &self,
        option: &MirLocalId,
    ) -> Result<(ProgramStatement, ProgramExpression), String> {
        use crate::kernel::program_expression::{equal, int32_literal, variable};
        let storage = self.shared_array_option(option)?;
        let check = program_assert(equal(variable(&storage.tag), int32_literal(1)));
        let reference = variable(&storage.pointer);
        let Some(index) = self.enumerate_fields.get(option) else {
            return Ok((check, reference));
        };
        let tuple_type = tuples::program_tuple_type(&[ProgramType::UInt64, storage.pointer_type()]);
        Ok((
            check,
            tuples::tuple_value(tuple_type, 2, vec![variable(index), reference]),
        ))
    }

    /// [`Self::shared_array_next`], also running `yielded` when it yields,
    /// before the iterator moves on.
    pub(super) fn shared_array_next_with(
        &self,
        iterator: &MirLocalId,
        option: &MirLocalId,
        yielded: ProgramStatement,
    ) -> Result<ProgramStatement, String> {
        let Some((state, destination)) = self
            .shared_array_iterators
            .get(iterator)
            .zip(self.shared_array_options.get(option))
            .filter(|(state, destination)| {
                state.slice_type().slice_data_type() == destination.pointer_type()
            })
        else {
            return Err("shared iterator Option element mismatch".into());
        };
        use crate::kernel::program_expression::int32_literal;
        let mut some = program_assign(destination.tag.clone(), int32_literal(1));
        for statement in [
            program_assign(destination.pointer.clone(), cursor(state)),
            yielded,
            advance(state),
        ] {
            some = program_seq(some, statement);
        }
        Ok(program_if(
            self.shared_array_has_next(iterator)?,
            some,
            program_assign(destination.tag.clone(), int32_literal(0)),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slice_iterator_fields_are_distinct_from_source_locals() {
        let export = crate::languages::rust::charon::decode(
            include_bytes!(
                "../../../../design/charon-trial/slice-iter/.click/captures/sum/sum.rs.ullbc"
            ),
            "sum.rs",
            include_bytes!("../../../../design/charon-trial/slice-iter/sum.rs"),
        )
        .unwrap();
        super::super::check_iterator_field_collisions(
            export,
            "sum",
            |ty| matches!(ty, Type::SharedArrayIterator { .. }),
            ["slice"],
            Type::Usize,
        );
    }
}
