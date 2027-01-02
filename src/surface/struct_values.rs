//! The value of a C or Rust struct in a contract: a datatype of one
//! constructor, named for the struct, whose fields are the struct's in
//! declaration order. `*p` at `struct pair*` is `pair(p->x, p->y)`, and two
//! struct values are equal when every field is.
//!
//! The kernel's datatype keeps its fields' types, not their names, so the
//! parser records the names on the program's datatype, for printing a
//! value back: as `*p` when its fields are `p`'s own, as `s->t` for an
//! embedded struct, else as a literal the parser reads, `(struct pair){ .x = a, .y = b }` in C and
//! `crate_name::Pair { x: a, y: b }` in Rust.

use super::{AlgebraicTypeApplication, AlgebraicTypeDefinition, InterfaceType, SyntaxTerm};
use crate::languages::interface::{RecordLayout, RecordProduct};
use std::collections::BTreeMap;
use std::sync::Arc;

// A struct with no imported datatype gets a private snapshot type. A
// program that already uses the record inline supplies its constructor.
const STRUCT_PREFIX: &str = "struct ";

pub(in crate::surface) fn type_name(record: &str) -> String {
    format!("{STRUCT_PREFIX}{record}")
}

pub(in crate::surface) fn record_name(ty: &str) -> Option<&str> {
    ty.strip_prefix(STRUCT_PREFIX)
}

/// The field names of a struct's value type, in its constructor's order,
/// and whether the struct is a Rust struct. The parser records it on the
/// program's own datatype for the struct, so each program spells its own
/// structs: two programs may declare different structs of one name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct StructValue {
    fields: Arc<[String]>,
    rust: bool,
}

impl StructValue {
    pub(in crate::surface) fn new(fields: Vec<String>, rust: bool) -> Self {
        Self {
            fields: fields.into(),
            rust,
        }
    }

    pub(in crate::surface) fn fields(&self) -> &[String] {
        &self.fields
    }
}

/// A record place and a literal denote the same ordered application.
/// An imported product keeps its declared type arguments and field order,
/// independently of the order in which the compiler laid out the object.
#[derive(Clone)]
pub(in crate::surface) struct Constructor {
    pub application: AlgebraicTypeApplication,
    pub variant: String,
    pub fields: Arc<[String]>,
}

impl Constructor {
    fn imported(product: &RecordProduct) -> Option<Self> {
        Some(Self {
            application: AlgebraicTypeApplication::of_enum_interface_type(
                InterfaceType::Parameter(product.value_type),
            )?,
            variant: product.variant.clone(),
            fields: product.fields.clone(),
        })
    }

    fn snapshot(name: String, value: &StructValue) -> Self {
        Self {
            application: AlgebraicTypeApplication::concrete(name.clone()),
            variant: name,
            fields: value.fields.clone(),
        }
    }

    pub(super) fn apply(self, arguments: Vec<SyntaxTerm>) -> SyntaxTerm {
        SyntaxTerm::AlgebraicConstructor {
            algebraic_type: self.application,
            variant: self.variant,
            arguments,
        }
    }
}

/// The parser and the elaborator resolve a record against the same two
/// indexes. A type already carried as a value has a declared product.
/// Other records have the private datatype recorded when first read.
pub(super) struct RecordValues<'a> {
    pub layouts: &'a BTreeMap<String, RecordLayout>,
    pub types: &'a BTreeMap<String, AlgebraicTypeDefinition>,
}

impl RecordValues<'_> {
    pub fn constructor(&self, record: &str) -> Result<Constructor, String> {
        crate::instrumentation::record_deterministic_work(1);
        let layout = self
            .layouts
            .get(record)
            .ok_or_else(|| format!("unknown struct declaration `{record}`"))?;
        if let Some(product) = layout.product() {
            Constructor::imported(product)
        } else {
            let name = type_name(record);
            self.types
                .get(&name)
                .and_then(AlgebraicTypeDefinition::struct_value)
                .map(|value| Constructor::snapshot(name, value))
        }
        .ok_or_else(|| format!("missing value type for record `{record}`"))
    }

    /// Read the declared fields in constructor order, at their actual
    /// offsets. Embedded records are values under the same rule.
    pub fn read(&self, place: SyntaxTerm, record: &str) -> Result<SyntaxTerm, String> {
        let constructor = self.constructor(record)?;
        let layout = &self.layouts[record];
        crate::instrumentation::record_deterministic_work(constructor.fields.len());
        let mut arguments = Vec::with_capacity(constructor.fields.len());
        for name in constructor.fields.iter() {
            let field = layout
                .field(name)
                .ok_or_else(|| format!("unknown record field `{name}`"))?;
            let access = super::parser::record_field_read(&place, name, field)?;
            arguments.push(match field.interface_type().struct_name() {
                Some(nested) => self.read(access, nested)?,
                None => access,
            });
        }
        Ok(constructor.apply(arguments))
    }
}

thread_local! {
    /// The struct value types of the program this thread verifies, by
    /// type name, for printing a value back. Set when the program's file is
    /// parsed, and captured with a returned error's report.
    static PROGRAM_STRUCT_VALUES: std::cell::RefCell<Option<Arc<BTreeMap<String, StructValue>>>> =
        const { std::cell::RefCell::new(None) };
}

/// Makes `definitions`' struct value types the ones values are spelled by.
pub(in crate::surface) fn enter_program_struct_values<'a>(
    definitions: impl IntoIterator<Item = &'a crate::surface::AlgebraicTypeDefinition>,
) {
    let values = definitions
        .into_iter()
        .filter_map(|definition| {
            Some((
                definition.name().to_string(),
                definition.struct_value()?.clone(),
            ))
        })
        .collect();
    PROGRAM_STRUCT_VALUES.with(|slot| *slot.borrow_mut() = Some(Arc::new(values)));
}

/// The program struct value types in force, kept for a lazy report.
#[derive(Clone)]
pub(in crate::surface) struct CapturedStructValues(Option<Arc<BTreeMap<String, StructValue>>>);

impl CapturedStructValues {
    pub(in crate::surface) fn capture() -> Self {
        Self(PROGRAM_STRUCT_VALUES.with(|slot| slot.borrow().clone()))
    }

    /// Makes these the struct value types in force and returns the ones they
    /// replaced.
    pub(in crate::surface) fn install(self) -> Self {
        Self(PROGRAM_STRUCT_VALUES.replace(self.0))
    }
}

/// How a value of struct value type `name` is spelled from its fields'
/// spellings: `*p` when each field is `p->field` (or `p.field`) for one `p`,
/// with any `old(...)` or `at(...)` around them all outside it, else a
/// literal. `None` when `name` is no struct value type.
pub(in crate::surface) fn spell(name: &str, spelled_fields: &[String]) -> Option<String> {
    let (fields, rust) = PROGRAM_STRUCT_VALUES.with(|slot| {
        let values = slot.borrow();
        let value = values.as_ref()?.get(name)?;
        Some((value.fields.clone(), value.rust))
    })?;
    if fields.len() != spelled_fields.len() {
        return None;
    }
    if let Some(place) = common_place(&fields, spelled_fields, rust) {
        return Some(place);
    }
    let display = crate::languages::rust::names::display_rust_names(record_name(name)?);
    use std::fmt::Write;
    let mut literal = if rust {
        format!("{display} {{ ")
    } else {
        format!("(struct {display}){{ ")
    };
    for (index, (field, value)) in fields.iter().zip(spelled_fields).enumerate() {
        if index != 0 {
            literal.push_str(", ");
        }
        if rust {
            write!(literal, "{field}: {value}").unwrap();
        } else {
            write!(literal, ".{field} = {value}").unwrap();
        }
    }
    literal.push_str(" }");
    Some(literal)
}

/// `*p` (inside one shared `old(...)`, `exact(...)` or `at(point, ...)`)
/// when each spelled field is `p->field` or `p.field` in order, and the
/// member `s->t` itself when each is `s->t.field`.
fn common_place(fields: &[String], spelled_fields: &[String], rust: bool) -> Option<String> {
    fn split_wrapper(spelled: &str) -> (&str, &str) {
        if let Some(body) = spelled.strip_suffix(')') {
            for prefix in ["old(", "exact("] {
                if let Some(inner) = body.strip_prefix(prefix) {
                    return (prefix, inner);
                }
            }
            if let Some((_, inner)) = body
                .strip_prefix("at(")
                .and_then(|rest| rest.split_once(", "))
            {
                return (&body[..body.len() - inner.len()], inner);
            }
        }
        ("", spelled)
    }
    let mut common = None;
    for (field, spelled) in fields.iter().zip(spelled_fields) {
        let (wrap, inner) = split_wrapper(spelled);
        let owner = inner.strip_suffix(field.as_str())?;
        let (base, embedded) = match owner.strip_suffix("->") {
            Some(base) => (base, false),
            // In C a member selected with `.` is a struct held by value, so
            // it is its own value. In Rust it can be a reference.
            None => {
                let base = owner.strip_suffix('.')?;
                (base, !rust && names_member(base))
            }
        };
        if base.is_empty() || common.is_some_and(|known| known != (wrap, base, embedded)) {
            return None;
        }
        common = Some((wrap, base, embedded));
    }
    let (wrap, base, embedded) = common?;
    let place = if embedded {
        base.to_string()
    } else {
        format!("*{}", parenthesized(base))
    };
    Some(if wrap.is_empty() {
        place
    } else {
        format!("{wrap}{place})")
    })
}

/// Whether `base` ends by selecting a member, as `s->t` and `s[0].t` do.
fn names_member(base: &str) -> bool {
    let selector = base.trim_end_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
    selector.len() < base.len() && (selector.ends_with("->") || selector.ends_with('.'))
}

/// `base` as an operand of a prefix `*`: a name or a field place stays as it
/// is, anything else is parenthesized.
fn parenthesized(base: &str) -> String {
    if base
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | ':' | '>' | '-'))
        && !base.starts_with('-')
    {
        base.to_string()
    } else {
        format!("({base})")
    }
}
