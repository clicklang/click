//! The compiler's layouts of the datatype values a crate holds: its enums,
//! tuples and the generic library types' instances. Nothing here knows a
//! library type; an instance is found by its full path and arguments.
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
            krate
                .type_decls
                .iter()
                .filter(|decl| {
                    matches!(
                        decl.item_meta.name.name.last(),
                        Some(a::PathElem::Instantiated(_))
                    )
                })
                .filter_map(|decl| {
                    let name = declaration_spelling(krate, decl.def_id, &[], &|_| None)?;
                    Some((name, declared_layout(decl)?))
                })
                .collect(),
        )
    }
}

/// Whether the crate declares or uses a generic type.
pub(super) fn uses_instances(krate: &a::TranslatedCrate) -> bool {
    krate
        .type_decls
        .iter()
        .any(|decl| !decl.generics.types.is_empty())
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
            Type::Enum { .. } | Type::Vec { .. } | Type::Tuple { .. }
        ) || self.value_layouts.borrow().contains_key(ty)
        {
            return;
        }
        // The function's own type parameter, at the scalar this instance
        // takes for it.
        let parameter = |index: usize| {
            let parameters = self.callable_parameters.borrow();
            scalar_spelling(parameters.get(index)?.as_ref()?)
        };
        let layout = match t.kind() {
            a::TyKind::Adt(r) if r.generics.types.is_empty() => {
                self.krate.type_decls.get(r.id).and_then(declared_layout)
            }
            _ => spelling(self.krate, t, &parameter)
                .and_then(|name| self.instance_layouts.0.get(&name).copied()),
        }
        // Rust fixes the size of an optional box, that of the box, for every
        // type the box can hold, so no instance has to state it.
        .or_else(|| {
            let payload = self.option_payload(t)?;
            matches!(self.ty(payload), Ok(Type::Box { .. })).then_some((8, 8))
        });
        if let Some(layout) = layout {
            self.value_layouts.borrow_mut().insert(ty.clone(), layout);
        }
    }

    /// The size and alignment of a generic struct field of type `ty`. Rust
    /// fixes no layout for a generic struct, and no safe code reads one, so
    /// Click lays each instance out itself: a scalar or a datatype value at
    /// its own size. `None` for a value whose size is `sizeof` its type.
    pub(super) fn model_field_layout(&self, ty: &Type) -> Result<Option<(u32, u32)>, String> {
        let scalar = |bytes| Ok(Some((bytes, bytes)));
        match ty {
            Type::Bool => scalar(1),
            Type::Box { .. } => scalar(8),
            Type::Parameter { .. } => Ok(None),
            Type::Enum { .. } => Ok(self.value_layouts.borrow().get(ty).copied()),
            integer if let Some(bits) = integer.integer_bits() => scalar(bits / 8),
            _ => Err(unsupported(
                "generic struct field other than a parameter, scalar, enum or box",
            )),
        }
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
