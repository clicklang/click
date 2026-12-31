//! Layouts whose sizes and field offsets are terms: an instance of a generic
//! struct at an abstract type, `Cell<T>`, whose field of `T` takes
//! `sizeof(T)` bytes. Its size is `sizeof(Cell<T>)` and each field's offset is
//! `offsetof(Cell<T>, field)`, numbers the instance fixes and Click does not
//! know. A layout whose field sizes are known keeps numbers
//! (`docs/internals/kernel.md#symbolic-layouts`).
//!
//! The terms are opaque applications. What a language says of every layout,
//! that distinct fields of one object never share a byte and that each field
//! lies inside its object, is decided by looking the terms up here: two
//! accesses at one base through two fields of one layout, each reaching no
//! further than its field, are apart. No pairwise fact is stated.

use super::{
    KernelTerm, MachineIntegerType, MachineOperandView, OffsetTree, OffsetView, TypeParameterName,
};
use std::sync::{Arc, Mutex};

/// The bytes an access reaches: a fixed count from its address, or, for a
/// value of an abstract type, its whole object, `[p, p + sizeof(T))`,
/// whose size the type fixes and Click does not know.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum AccessExtent {
    Bytes(u32),
    Object(TypeParameterName),
}

impl From<u32> for AccessExtent {
    fn from(bytes: u32) -> Self {
        Self::Bytes(bytes)
    }
}

impl std::fmt::Display for AccessExtent {
    /// A byte count, or `sizeof(T)`, as Surface spells it.
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Bytes(bytes) => write!(formatter, "{bytes}"),
            Self::Object(parameter) => write!(formatter, "sizeof({})", parameter.name()),
        }
    }
}

impl AccessExtent {
    /// The extent of a value of `program_type` held whole.
    pub fn of_type(program_type: super::ProgramType) -> Self {
        match program_type {
            super::ProgramType::Parameter(parameter) if parameter.has_abstract_size() => {
                Self::Object(parameter)
            }
            other => Self::Bytes(other.byte_width()),
        }
    }

    /// The extent of a value of `algebraic_type` read whole: its object,
    /// `sizeof(T)`, for a type Click knows only by name, and the model's
    /// width for an algebraic value it lays out itself.
    pub fn of_algebraic(algebraic_type: &super::AlgebraicType) -> Self {
        if let parameter = TypeParameterName::of(algebraic_type)
            && parameter.has_abstract_size()
        {
            Self::Object(parameter)
        } else {
            Self::Bytes(TypeParameterName::of(algebraic_type).cell_width())
        }
    }

    /// The extent's byte count, when it is a number.
    pub fn bytes(self) -> Option<u32> {
        match self {
            Self::Bytes(bytes) => Some(bytes),
            Self::Object(_) => None,
        }
    }

    pub(crate) fn matches_written_operand(self, operand: MachineOperandView<'_>) -> bool {
        match self {
            Self::Bytes(bytes) => {
                operand.written_literal_bits()
                    == Some((super::MachineIntegerType::UInt64, u128::from(bytes)))
            }
            Self::Object(parameter) => parameter.matches_size_operand(operand),
        }
    }

    /// The extent as a 64-bit term: its count, or `sizeof(T)`.
    pub fn term(self) -> KernelTerm {
        match self {
            Self::Bytes(bytes) => {
                KernelTerm::machine_word(MachineIntegerType::UInt64, u128::from(bytes))
            }
            Self::Object(parameter) => parameter.size_term(),
        }
    }
}

/// One registered symbolic layout.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct SymbolicLayoutName(u32);

/// Where a field starts in its object: a number, or the field's
/// `offsetof` term in a symbolic layout.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum LayoutOffset {
    Bytes(u32),
    Field(SymbolicLayoutName, u32),
}

impl From<u32> for LayoutOffset {
    fn from(bytes: u32) -> Self {
        Self::Bytes(bytes)
    }
}

impl std::fmt::Display for LayoutOffset {
    /// A number, or `offsetof(L, f)`, as Surface spells it.
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Bytes(bytes) => write!(formatter, "{bytes}"),
            Self::Field(layout, field) => {
                write!(
                    formatter,
                    "offsetof({}, {})",
                    layout.name(),
                    layout.field_name(*field)
                )
            }
        }
    }
}

impl LayoutOffset {
    /// The offset's byte count, when it is a number.
    pub fn bytes(self) -> Option<u32> {
        match self {
            Self::Bytes(bytes) => Some(bytes),
            Self::Field(..) => None,
        }
    }

    /// The byte count of an offset in a concrete layout. Only code that has
    /// already refused symbolic layouts calls this.
    pub fn concrete(self) -> u32 {
        self.bytes()
            .expect("a byte offset of a concrete layout; symbolic layouts use their terms")
    }

    /// The offset as a 64-bit term.
    pub fn term(self) -> KernelTerm {
        match self {
            Self::Bytes(bytes) => {
                KernelTerm::machine_word(MachineIntegerType::UInt64, u128::from(bytes))
            }
            Self::Field(layout, field) => layout.offset_term(field),
        }
    }
}

/// Where in an object of a symbolic layout some bytes lie.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PlaceInLayout {
    /// In a field at an `offsetof` term.
    Field(u32),
    /// This many bytes into the fixed prefix.
    Prefix(u32),
}

/// A size: a number, or the `sizeof` term of a symbolic layout.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum LayoutSize {
    Bytes(u32),
    Of(SymbolicLayoutName),
}

impl From<u32> for LayoutSize {
    fn from(bytes: u32) -> Self {
        Self::Bytes(bytes)
    }
}

impl LayoutSize {
    pub fn bytes(self) -> Option<u32> {
        match self {
            Self::Bytes(bytes) => Some(bytes),
            Self::Of(_) => None,
        }
    }

    pub fn concrete(self) -> u32 {
        self.bytes()
            .expect("the size of a concrete layout; symbolic layouts use their terms")
    }

    pub fn term(self) -> KernelTerm {
        match self {
            Self::Bytes(bytes) => {
                KernelTerm::machine_word(MachineIntegerType::UInt64, u128::from(bytes))
            }
            Self::Of(layout) => layout.size_term(),
        }
    }

    /// What an access of the whole object reaches: its bytes, or for a
    /// symbolic layout an object of the layout's value type.
    pub fn extent(self) -> AccessExtent {
        match self {
            Self::Bytes(bytes) => AccessExtent::Bytes(bytes),
            Self::Of(layout) => AccessExtent::Object(layout.value_type()),
        }
    }
}

/// One field of a symbolic layout: its name, the type a cell of it holds
/// (none for an embedded record), the bytes it takes, and, for a field the
/// language places before any field whose size or alignment the layout's
/// abstract types fix, its byte offset.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SymbolicField {
    pub name: String,
    pub field_type: Option<super::ProgramType>,
    pub extent: AccessExtent,
    pub fixed_offset: Option<u32>,
}

impl SymbolicField {
    /// A field at an `offsetof` term holding a value of `field_type`.
    pub fn placed(name: String, field_type: super::ProgramType) -> Self {
        Self {
            name,
            field_type: Some(field_type),
            extent: AccessExtent::of_type(field_type),
            fixed_offset: None,
        }
    }
}

struct Entry {
    name: String,
    /// The type of a value of the layout held whole, keyed by its content.
    value_type: TypeParameterName,
    fields: Vec<(String, AccessExtent)>,
    field_types: Vec<Option<super::ProgramType>>,
    fixed_offsets: Vec<Option<u32>>,
    /// The bytes `[0, prefix_end)` the fixed fields lie in; every field at
    /// a term starts at or after it.
    prefix_end: u32,
    size_term: Arc<str>,
    offset_terms: Vec<Arc<str>>,
}

#[derive(Default)]
struct Registry {
    layouts: Vec<&'static Entry>,
    /// Each term name's layout, and its field for an offset.
    terms: std::collections::HashMap<Arc<str>, (SymbolicLayoutName, Option<u32>)>,
}

static LAYOUTS: Mutex<Option<Registry>> = Mutex::new(None);

fn with_registry<R>(f: impl FnOnce(&mut Registry) -> R) -> R {
    let mut guard = LAYOUTS.lock().expect("symbolic layouts");
    f(guard.get_or_insert_with(Registry::default))
}

impl SymbolicLayoutName {
    /// The layout of `name` with `fields` in declaration order, each a
    /// scalar, a pointer, or a value of an abstract type, every one at an
    /// `offsetof` term. One name and field list is one layout.
    pub fn intern(name: &str, typed_fields: Vec<(String, super::ProgramType)>) -> Self {
        Self::intern_fields(
            name,
            typed_fields
                .into_iter()
                .map(|(field, field_type)| SymbolicField::placed(field, field_type))
                .collect(),
            0,
        )
    }

    /// The layout of `name` with `fields` in declaration order, the fixed
    /// ones first: a language that places each field after the ones before
    /// it fixes the offsets up to the first field an abstract type sizes or
    /// aligns, and only the rest are terms. `reserved_prefix` bytes at the
    /// start belong to no field, as a polymorphic class's vtable pointer.
    pub fn intern_fields(
        name: &str,
        symbolic_fields: Vec<SymbolicField>,
        reserved_prefix: u32,
    ) -> Self {
        let field_types = symbolic_fields
            .iter()
            .map(|field| field.field_type)
            .collect::<Vec<_>>();
        let fixed_offsets = symbolic_fields
            .iter()
            .map(|field| field.fixed_offset)
            .collect::<Vec<_>>();
        let prefix_end = symbolic_fields
            .iter()
            .filter_map(|field| Some(field.fixed_offset? + field.extent.bytes()?))
            .max()
            .unwrap_or(0)
            .max(reserved_prefix);
        let fields = symbolic_fields
            .into_iter()
            .map(|field| (field.name, field.extent))
            .collect::<Vec<_>>();
        // The layout's identity is its content: two programs' layouts of one
        // name with different fields are different layouts with different
        // terms, and the name a layout's terms carry does not depend on what
        // else the process has seen.
        let key = content_key(name, &fields, &field_types, &fixed_offsets, prefix_end);
        let value_type = TypeParameterName::intern_keyed(name, &key);
        let size_term: Arc<str> = value_type.size_call_name().into();
        with_registry(|registry| {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(&(id, None)) = registry.terms.get(&size_term) {
                let known = registry.layouts[id.0 as usize];
                assert!(
                    known.fields == fields
                        && known.field_types == field_types
                        && known.fixed_offsets == fixed_offsets
                        && known.prefix_end == prefix_end,
                    "symbolic layout key collision for `{name}`"
                );
                return id;
            }
            let id = Self(registry.layouts.len() as u32);
            let term_name = value_type.term_name();
            let offset_terms = fields
                .iter()
                .map(|(field, _)| Arc::<str>::from(format!("offsetof<{term_name}, {field}>")))
                .collect::<Vec<_>>();
            registry.terms.insert(size_term.clone(), (id, None));
            for (index, term) in offset_terms.iter().enumerate() {
                registry
                    .terms
                    .insert(term.clone(), (id, Some(index as u32)));
            }
            registry.layouts.push(Box::leak(Box::new(Entry {
                name: name.to_string(),
                value_type,
                fields,
                field_types,
                fixed_offsets,
                prefix_end,
                size_term,
                offset_terms,
            })));
            id
        })
    }

    fn entry(self) -> &'static Entry {
        with_registry(|registry| registry.layouts[self.0 as usize])
    }

    /// The type of a value of the struct held whole, a by-value argument or
    /// result: an object of the struct's size, whose fields this layout
    /// places.
    pub fn value_type(self) -> TypeParameterName {
        self.entry().value_type
    }

    /// The layout of the struct whose values have type `value_type`.
    pub(crate) fn of_value_type(value_type: TypeParameterName) -> Option<Self> {
        let size: Arc<str> = value_type.size_call_name().into();
        with_registry(|registry| match registry.terms.get(&size) {
            Some(&(layout, None)) => Some(layout),
            _ => None,
        })
    }

    /// Where an access of `width` bytes at `pointer` lies in an object of this
    /// layout at `object`, both offsets of one base: `None` when the terms do
    /// not say, or put it outside one field and the fixed prefix.
    pub(crate) fn place_in_object(
        self,
        object: Option<&super::AddressOffset>,
        pointer: &super::AddressOffset,
        width: u32,
    ) -> Option<PlaceInLayout> {
        let is_object = |offset: Option<&super::AddressOffset>| match (object, offset) {
            (Some(object), Some(offset)) => object == offset,
            (Some(one), None) | (None, Some(one)) => one.as_const() == Some(0),
            (None, None) => true,
        };
        if let Some((rest, layout, field)) = Self::field_displacement(pointer) {
            return (layout == self
                && is_object(rest)
                && self.field_offset(field).bytes().is_none()
                && self.within_field(field, AccessExtent::Bytes(width)))
            .then_some(PlaceInLayout::Field(field));
        }
        let offset = Self::constant_displacement(object, pointer)?;
        self.within_prefix(offset, AccessExtent::Bytes(width))
            .then_some(PlaceInLayout::Prefix(offset))
    }

    /// The struct type's name, as Surface spells it.
    pub fn name(self) -> &'static str {
        &self.entry().name
    }

    pub fn field_name(self, field: u32) -> &'static str {
        &self.entry().fields[field as usize].0
    }

    pub fn field_index(self, field: &str) -> Option<u32> {
        self.entry()
            .fields
            .iter()
            .position(|(name, _)| name == field)
            .map(|index| index as u32)
    }

    /// The type of a value held in field `field`, `None` for an embedded
    /// record.
    pub fn field_type(self, field: u32) -> Option<super::ProgramType> {
        self.entry().field_types[field as usize]
    }

    /// Where field `field` starts: its fixed byte offset, or its `offsetof`
    /// term.
    pub fn field_offset(self, field: u32) -> LayoutOffset {
        match self.entry().fixed_offsets[field as usize] {
            Some(bytes) => LayoutOffset::Bytes(bytes),
            None => LayoutOffset::Field(self, field),
        }
    }

    /// The end of the fixed prefix, `[0, prefix_end)`: no field at a term
    /// starts before it.
    pub fn prefix_end(self) -> u32 {
        self.entry().prefix_end
    }

    /// The bytes field `field` takes.
    pub fn field_extent(self, field: u32) -> AccessExtent {
        self.entry().fields[field as usize].1
    }

    pub fn field_count(self) -> u32 {
        self.entry().fields.len() as u32
    }

    /// Whether the object is at least one byte: some field takes a known,
    /// nonzero number of bytes. A field of abstract type may take none.
    pub fn size_is_positive(self) -> bool {
        self.entry().prefix_end > 0
            || self
                .entry()
                .fields
                .iter()
                .any(|(_, extent)| matches!(extent, AccessExtent::Bytes(bytes) if *bytes > 0))
    }

    pub fn size_expression(self) -> super::ProgramExpression {
        super::ProgramExpression::value(self.size_value())
    }

    pub fn size_term(self) -> KernelTerm {
        crate::kernel::program_expression::layout_query_root(self.entry().size_term.to_string())
    }

    pub(crate) fn size_value(self) -> crate::kernel::ExecutionValue {
        crate::kernel::ExecutionValue::Shared(self.size_term())
    }

    fn offset_value(self, field: u32) -> crate::kernel::ExecutionValue {
        crate::kernel::ExecutionValue::Shared(self.offset_term(field))
    }

    pub fn offset_spec_expression(self, field: u32) -> super::SpecExpression {
        super::SpecExpression::value(self.offset_value(field))
    }

    pub fn offset_program_expression(self, field: u32) -> super::ProgramExpression {
        super::ProgramExpression::value(self.offset_value(field))
    }

    /// `offsetof(name, field)`.
    pub fn offset_term(self, field: u32) -> KernelTerm {
        crate::kernel::program_expression::layout_query_root(
            self.entry().offset_terms[field as usize].to_string(),
        )
    }

    /// The last displacement of an address offset when it is a field's,
    /// `rest + offsetof(L, f)`: the offset before it, if any, the layout,
    /// and the field.
    pub fn field_displacement(
        offset: &super::AddressOffset,
    ) -> Option<(Option<&super::AddressOffset>, Self, u32)> {
        let (rest, last) = match offset.view() {
            OffsetView::Add(rest, last) => (Some(rest), last),
            _ => (None, offset),
        };
        let OffsetView::Int64Scaled {
            index: value,
            byte_width: 1,
            ..
        } = last.view()
        else {
            return None;
        };
        let (layout, Some(field)) = Self::of_operand(value.operand_view())? else {
            return None;
        };
        Some((rest, layout, field))
    }

    /// The constant byte displacement of `offset` from an object starting at
    /// `rest` (offset 0 when there is none): `rest` itself is 0, and
    /// `rest + c` or, from a constant start, the constant `c` is `c`.
    pub(crate) fn constant_displacement(
        rest: Option<&super::AddressOffset>,
        offset: &super::AddressOffset,
    ) -> Option<u32> {
        let zero;
        let start = match rest {
            Some(rest) => rest,
            None => {
                zero = super::AddressOffset::constant(0);
                &zero
            }
        };
        if offset == start {
            return Some(0);
        }
        let displacement = match (start.view(), offset.view()) {
            (OffsetView::Constant(start), OffsetView::Constant(at)) => at.checked_sub(start)?,
            (_, OffsetView::Add(left, right)) if left == start => match right.view() {
                OffsetView::Constant(at) => at,
                _ => return None,
            },
            _ => return None,
        };
        u32::try_from(displacement).ok()
    }

    /// Whether an access of `bytes` at displacement `offset` of an object of
    /// this layout lies in its fixed prefix, which no field at a term
    /// reaches.
    pub(crate) fn within_prefix(self, offset: u32, bytes: AccessExtent) -> bool {
        bytes
            .bytes()
            .and_then(|bytes| offset.checked_add(bytes))
            .is_some_and(|end| end <= self.prefix_end())
    }

    /// Whether field `field`, a hole, meets the bytes `[offset, offset +
    /// bytes)` of the fixed prefix.
    pub(crate) fn fixed_field_meets(self, field: u32, offset: u32, bytes: u32) -> bool {
        let entry = self.entry();
        let (Some(start), Some(width)) = (
            entry.fixed_offsets[field as usize],
            entry.fields[field as usize].1.bytes(),
        ) else {
            return false;
        };
        offset < start + width && start < offset.saturating_add(bytes)
    }

    /// Whether an access of `access` bytes at the start of field `field`
    /// stays inside the field.
    pub fn within_field(self, field: u32, access: AccessExtent) -> bool {
        let extent = self.field_extent(field);
        // No bytes are inside any field.
        access == AccessExtent::Bytes(0)
            || access == extent
            || matches!((access, extent), (AccessExtent::Bytes(a), AccessExtent::Bytes(f)) if a <= f)
    }

    /// A size query identifies its layout. An offset query also identifies a field.
    pub fn of_operand(operand: MachineOperandView<'_>) -> Option<(Self, Option<u32>)> {
        let (name, words) = operand.word_call()?;
        if !words.is_empty() || !(name.starts_with("offsetof<") || name.starts_with("sizeof<")) {
            return None;
        }
        with_registry(|registry| registry.terms.get(name).copied())
    }
}

/// The Surface spelling of a size, alignment or offset term: `sizeof(T)`
/// for `sizeof<T>`, `alignof(T)` for `alignof<T>`, `offsetof(L, f)` for
/// `offsetof<L, f>`. `None` for any other application. A symbolic layout's
/// terms carry its content key, `sizeof<Cell<T>@k>`; the spelling drops it,
/// `sizeof(Cell<T>)`, which the program that declares `Cell<T>` reads back
/// as its own layout's term. This is the one place the key is dropped.
pub fn layout_term_spelling(name: &str, arguments: usize) -> Option<String> {
    layout_term_spelling_with(name, arguments, |ty| ty.into())
}

/// A source language can name a datatype differently from its kernel
/// application. Keep that choice separate from the layout query's identity.
pub fn layout_term_spelling_with(
    name: &str,
    arguments: usize,
    type_name: impl Fn(&str) -> std::borrow::Cow<'_, str>,
) -> Option<String> {
    if arguments != 0 {
        return None;
    }
    for function in ["sizeof", "alignof"] {
        if let Some(inner) = name
            .strip_prefix(function)
            .and_then(|rest| rest.strip_prefix('<'))
            .and_then(|rest| rest.strip_suffix('>'))
        {
            return Some(format!(
                "{function}({})",
                type_name(without_content_key(inner))
            ));
        }
    }
    let inner = name.strip_prefix("offsetof<")?.strip_suffix('>')?;
    let (layout, field) = inner.rsplit_once(", ")?;
    Some(format!(
        "offsetof({}, {field})",
        type_name(without_content_key(layout))
    ))
}

fn without_content_key(name: &str) -> &str {
    name.rsplit_once('@').map_or(name, |(name, _)| name)
}

/// A layout's content key: a hash of its name and fields, each field type
/// spelled by the names its types' terms carry, never by interned ids, so
/// the key is the same in every process.
fn content_key(
    name: &str,
    fields: &[(String, AccessExtent)],
    field_types: &[Option<super::ProgramType>],
    fixed_offsets: &[Option<u32>],
    prefix_end: u32,
) -> String {
    let content = format!("{name}|{fields:?}|{field_types:?}|{fixed_offsets:?}|{prefix_end}");
    // FNV-1a: fixed, so the key does not depend on the build or the process.
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in content.bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("{hash:016x}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::ProgramType;

    /// Two programs declare different layouts of one name, `Cell<T>`. Each
    /// layout's size and offset terms resolve to that layout, whichever was
    /// interned last, and spell as the name the program wrote.
    #[test]
    fn layouts_of_one_name_keep_their_own_terms() {
        let _session = crate::kernel::VerificationSession::enter();
        let parameter = ProgramType::Parameter(TypeParameterName::intern("T"));
        let counted = || {
            SymbolicLayoutName::intern(
                "CollidingCell<T>",
                vec![
                    ("value".into(), parameter),
                    ("reads".into(), ProgramType::UInt64),
                ],
            )
        };
        let plain = || {
            SymbolicLayoutName::intern(
                "CollidingCell<T>",
                vec![
                    ("value".into(), parameter),
                    ("flag".into(), ProgramType::Int32),
                ],
            )
        };
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let first = counted();
        let first_size = first.size_term();
        let second = plain();
        assert_ne!(first, second);
        assert_ne!(first.value_type(), second.value_type());
        assert_eq!(first.value_type().name(), "CollidingCell<T>");
        assert_ne!(first_size, second.size_term());
        for layout in [first, second] {
            for (value, expected) in [
                (layout.size_value(), layout.size_term()),
                (layout.offset_value(1), layout.offset_term(1)),
            ] {
                let crate::kernel::ExecutionValue::Shared(root) = value else {
                    panic!("layout query must retain its call")
                };
                assert_eq!(root, expected);
            }
            assert_eq!(
                SymbolicLayoutName::of_operand(MachineOperandView::Shared(&layout.size_term())),
                Some((layout, None))
            );
            assert_eq!(
                SymbolicLayoutName::of_operand(MachineOperandView::Shared(&layout.offset_term(1))),
                Some((layout, Some(1)))
            );
            assert_eq!(
                TypeParameterName::of_size_operand(
                    layout.size_value().written_machine().unwrap().1
                ),
                Some(layout.value_type())
            );
            let size = layout.size_term();
            let (name, arguments) = MachineOperandView::Shared(&size)
                .word_call()
                .expect("size query");
            assert_eq!(
                layout_term_spelling(name, arguments.len()).as_deref(),
                Some("sizeof(CollidingCell<T>)")
            );
        }
        // Interning again, after the other layout, names the same terms.
        assert_eq!(counted(), first);
        assert_eq!(counted().size_term(), first_size);
        let offset = second.offset_term(1);
        let (name, arguments) = MachineOperandView::Shared(&offset)
            .word_call()
            .expect("field offset query");
        assert_eq!(
            layout_term_spelling(name, arguments.len()).as_deref(),
            Some("offsetof(CollidingCell<T>, flag)")
        );
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }
}
