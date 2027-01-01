//! The compiler's layouts of the datatype values a crate holds: its enums,
//! tuples and the generic library types' instances. Look up a captured
//! layout by full path and arguments before using a library guarantee.
use super::*;

/// The size and alignment of each instance of a generic type, by its
/// spelling ([`spelling`]).
#[derive(Default, serde::Serialize, serde::Deserialize)]
#[serde(transparent)]
pub(super) struct InstanceLayouts(BTreeMap<String, (u32, u32)>);

impl InstanceLayouts {
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The instances a monomorphic translation declares.
    pub(super) fn of(krate: &a::TranslatedCrate) -> Self {
        Self(
            instances(krate)
                .filter_map(|(name, decl)| Some((name, declared_layout(decl)?)))
                .collect(),
        )
    }
}

/// The field offsets of each instance of the crate's generic structs, by its
/// spelling, in declaration order.
#[derive(Default, serde::Serialize, serde::Deserialize)]
#[serde(transparent)]
pub(super) struct InstanceOffsets(BTreeMap<String, Vec<u32>>);

impl InstanceOffsets {
    /// The instances a monomorphic translation declares.
    pub(super) fn of(krate: &a::TranslatedCrate) -> Self {
        Self(
            instances(krate)
                .filter(|(_, decl)| {
                    decl.item_meta.is_local && matches!(decl.kind, a::TypeDeclKind::Struct(_))
                })
                .filter_map(|(name, decl)| Some((name, declared_offsets(decl)?)))
                .collect(),
        )
    }
}

/// Each generic instance a monomorphic translation declares, by its spelling.
fn instances(krate: &a::TranslatedCrate) -> impl Iterator<Item = (String, &a::TypeDecl)> {
    krate.type_decls.iter().filter_map(|decl| {
        matches!(
            decl.item_meta.name.name.last(),
            Some(a::PathElem::Instantiated(_))
        )
        .then(|| declaration_spelling(krate, decl.def_id, &[], &|_| None))
        .flatten()
        .map(|name| (name, decl))
    })
}

/// A struct's layout as rustc states it: its size, its alignment and its
/// fields' offsets in declaration order.
#[derive(Clone)]
pub(super) struct RecordLayout {
    pub(super) size: u32,
    pub(super) alignment: u32,
    pub(super) offsets: Vec<u32>,
}

/// The offsets rustc states for `decl`, a struct. For a generic declaration,
/// `None` when they depend on its arguments.
fn declared_offsets(decl: &a::TypeDecl) -> Option<Vec<u32>> {
    let layout = decl.layout.get(out::TARGET)?;
    let fields = &layout.variant_layouts.first()?.as_ref()?.field_offsets;
    fields
        .iter()
        .map(|offset| u32::try_from(offset.chosen?).ok())
        .collect()
}

/// Whether the crate declares or uses a generic type.
pub(super) fn uses_instances(krate: &a::TranslatedCrate) -> bool {
    krate
        .type_decls
        .iter()
        .any(|decl| !decl.generics.types.is_empty())
}

/// Whether the crate itself declares a generic struct.
pub(super) fn declares_generic_struct(krate: &a::TranslatedCrate) -> bool {
    krate.type_decls.iter().any(|decl| {
        decl.item_meta.is_local
            && !decl.generics.types.is_empty()
            && matches!(decl.kind, a::TypeDeclKind::Struct(_))
    })
}

fn declared_layout(decl: &a::TypeDecl) -> Option<(u32, u32)> {
    let layout = decl.layout.get(out::TARGET)?;
    Some((
        concrete_size(&layout.size).ok()?,
        concrete_size(&layout.align).ok()?,
    ))
}

type Parameters<'a> = &'a dyn Fn(usize) -> Option<String>;

fn arguments(
    krate: &a::TranslatedCrate,
    types: &[a::Ty],
    parameters: Parameters<'_>,
) -> Option<String> {
    let types = types
        .iter()
        .map(|ty| spelling(krate, ty, parameters))
        .collect::<Option<Vec<_>>>()?;
    Some(if types.is_empty() {
        String::new()
    } else {
        format!("<{}>", types.join(","))
    })
}

fn declaration_spelling(
    krate: &a::TranslatedCrate,
    id: a::TypeDeclId,
    types: &[a::Ty],
    parameters: Parameters<'_>,
) -> Option<String> {
    let decl = krate.type_decls.get(id)?;
    let mut path = Vec::new();
    let mut instance = arguments(krate, types, parameters)?;
    for part in &decl.item_meta.name.name {
        match part {
            a::PathElem::Ident(name, d) if d.is_zero() => path.push(name.clone()),
            a::PathElem::Builtin(name, d) if d.is_zero() => path.push(format!("{name:?}")),
            a::PathElem::Instantiated(binder) => {
                let generics = &binder.skip_binder;
                if !generics.const_generics.is_empty() {
                    return None;
                }
                instance = arguments(krate, generics.types.as_raw_slice(), parameters)?;
            }
            _ => return None,
        }
    }
    Some(path.join("::") + &instance)
}

/// The full spelling of `ty`, the same in the generic and the monomorphic
/// translation. `parameters` spells a type parameter by its index. `None`
/// for a type an instance's layout is not looked up at.
fn spelling(krate: &a::TranslatedCrate, ty: &a::Ty, parameters: Parameters<'_>) -> Option<String> {
    crate::instrumentation::record_deterministic_work(1);
    Some(match ty.kind() {
        a::TyKind::Scalar(scalar) => format!("{scalar:?}"),
        a::TyKind::Ref(_, pointee, kind) => {
            format!("&{kind:?} {}", spelling(krate, pointee, parameters)?)
        }
        a::TyKind::Slice(element, _) => format!("[{}]", spelling(krate, element, parameters)?),
        a::TyKind::Array(element, length, _) => format!(
            "[{};{}]",
            spelling(krate, element, parameters)?,
            length.as_usize_literal()?
        ),
        a::TyKind::TypeVar(a::DeBruijnVar::Bound(depth, id)) if depth.index == 0 => {
            parameters(id.index())?
        }
        a::TyKind::Adt(r) if r.generics.const_generics.is_empty() => {
            declaration_spelling(krate, r.id, r.generics.types.as_raw_slice(), parameters)?
        }
        _ => return None,
    })
}

impl Adapter<'_> {
    /// Keep the layout of `t`, whose adapted type is `ty`, when it is a
    /// datatype value.
    pub(super) fn record_value_layout(&self, t: &a::Ty, ty: &Type) {
        if !matches!(
            ty,
            Type::Enum { .. } | Type::Collection { .. } | Type::Tuple { .. }
        ) || self.value_layouts.borrow().contains_key(ty)
        {
            return;
        }
        // Like a record, a generic enum can have a fixed layout for
        // every argument. The compiler can supply it on the declaration
        // even when there is no concrete instance to look up.
        let layout = match t.kind() {
            a::TyKind::Adt(r) => self.krate.type_decls.get(r.id).and_then(declared_layout),
            _ => None,
        }
        .or_else(|| {
            self.instance_spelling(t)
                .and_then(|name| self.instance_layouts.0.get(&name).copied())
        })
        // Only use the library's size guarantee with the allocator it
        // names. A different collection must supply its own layout.
        .or_else(|| {
            let word = self
                .krate
                .target_information
                .get(out::TARGET)?
                .target_pointer_size;
            let word = u32::try_from(word).ok()?;
            if let Type::Collection { constructor, .. } = ty {
                let words = super::super::standard_library::layout_words(constructor)?;
                return self
                    .is_globally_allocated(t)
                    .then_some((words * word, word));
            }
            let payload = self.option_payload(t)?;
            (matches!(self.ty(payload), Ok(Type::Box { .. }))
                && self.is_globally_allocated(payload))
            .then_some((word, word))
        });
        if let Some(layout) = layout {
            self.value_layouts.borrow_mut().insert(ty.clone(), layout);
        }
    }

    /// Whether the box or collection `t` has the standard allocator, which takes
    /// no space in it. Another may take some.
    fn is_globally_allocated(&self, t: &a::Ty) -> bool {
        let a::TyKind::Adt(r) = t.kind() else {
            return false;
        };
        let allocator = match r.generics.types.as_raw_slice() {
            [_, allocator] => allocator.kind(),
            _ => return false,
        };
        matches!(allocator, a::TyKind::Adt(r) if self.krate.type_decls.get(r.id)
            .is_some_and(|decl| decl.item_meta.lang_item == Some(LangItem::GlobalAlloc)))
    }

    /// [`spelling`] of `t`, with each type parameter in scope at the type
    /// this instance takes for it. `None` at an abstract one.
    fn instance_spelling(&self, t: &a::Ty) -> Option<String> {
        spelling(self.krate, t, &|index| {
            if let Some(Some(name)) = self.parameter_spellings.borrow().get(index) {
                return Some(name.clone());
            }
            scalar_spelling(self.callable_parameters.borrow().get(index)?.as_ref()?)
        })
    }

    pub(super) fn argument_spellings(
        &self,
        arguments: &a::IndexVec<a::TypeVarId, a::Ty>,
    ) -> Vec<Option<String>> {
        arguments
            .iter()
            .map(|argument| self.instance_spelling(argument))
            .collect()
    }

    /// Keep the layout of `t`, an instance of the crate's generic struct
    /// `id` named `name`: the one its declaration has at every argument, or
    /// the instance's own. An instance with neither is laid out in terms.
    pub(super) fn record_struct_layout(&self, t: &a::Ty, id: a::TypeDeclId, name: &str) {
        if self.record_layouts.borrow().contains_key(name) {
            return;
        }
        let decl = self.krate.type_decls.get(id);
        let layout = decl
            .and_then(|decl| Some((declared_layout(decl)?, declared_offsets(decl)?)))
            .or_else(|| {
                let instance = self.instance_spelling(t)?;
                Some((
                    *self.instance_layouts.0.get(&instance)?,
                    self.instance_offsets?.0.get(&instance)?.clone(),
                ))
            });
        if let Some(((size, alignment), offsets)) = layout {
            self.record_layouts.borrow_mut().insert(
                name.into(),
                RecordLayout {
                    size,
                    alignment,
                    offsets,
                },
            );
        }
    }
}

/// The alignment every instance of a struct with a field of type `ty` has at
/// least.
pub(super) fn least_alignment(
    ty: &Type,
    layouts: &BTreeMap<Type, (u32, u32)>,
) -> Result<u32, String> {
    match ty {
        Type::Bool | Type::Parameter { .. } | Type::Enum { .. } => Ok(1),
        Type::Box { .. } => Ok(8),
        // The element type and the indexed operations alone imply no
        // layout. Use the same evidence as a size query of this field.
        Type::Collection { .. } => Ok(layouts.get(ty).map_or(1, |&(_, alignment)| alignment)),
        integer if let Some(bits) = integer.integer_bits() => Ok(bits / 8),
        _ => Err(unsupported(
            "generic struct field other than a parameter, scalar, enum, collection or box",
        )),
    }
}

/// [`spelling`] of a scalar type parameter's instance.
fn scalar_spelling(ty: &Type) -> Option<String> {
    use a::{IntTy, IntegerTy, ScalarTy, UIntTy};
    let scalar = match ty {
        Type::Bool => ScalarTy::Bool,
        Type::I8 => ScalarTy::Integer(IntegerTy::Signed(IntTy::I8)),
        Type::I16 => ScalarTy::Integer(IntegerTy::Signed(IntTy::I16)),
        Type::I32 => ScalarTy::Integer(IntegerTy::Signed(IntTy::I32)),
        Type::I64 => ScalarTy::Integer(IntegerTy::Signed(IntTy::I64)),
        Type::Isize => ScalarTy::Integer(IntegerTy::Signed(IntTy::Isize)),
        Type::U8 => ScalarTy::Integer(IntegerTy::Unsigned(UIntTy::U8)),
        Type::U16 => ScalarTy::Integer(IntegerTy::Unsigned(UIntTy::U16)),
        Type::U32 => ScalarTy::Integer(IntegerTy::Unsigned(UIntTy::U32)),
        Type::U64 => ScalarTy::Integer(IntegerTy::Unsigned(UIntTy::U64)),
        Type::Usize => ScalarTy::Integer(IntegerTy::Unsigned(UIntTy::Usize)),
        _ => return None,
    };
    Some(format!("{scalar:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn indexed_fields_only_inherit_alignment_from_their_own_layout() {
        let field = |name: &str, element| Type::Collection {
            constructor: name.into(),
            element: Box::new(element),
        };
        let recorded = field("One", Type::U32);
        let layouts = BTreeMap::from([(recorded.clone(), (12, 4))]);
        assert_eq!(least_alignment(&recorded, &layouts), Ok(4));
        assert_eq!(least_alignment(&field("Two", Type::U32), &layouts), Ok(1));
        assert_eq!(least_alignment(&field("One", Type::U64), &layouts), Ok(1));
    }
}
