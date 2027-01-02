//! Parse a trusted Rust interface header once. Use binder positions for type
//! identity so companion contracts can use different parameter names.
use super::{Backing, Handle, Loan, Name};
use crate::languages::rust::charon::EnumInstances;
use crate::languages::rust::schema::Type;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Shape {
    Slot(usize),
    Named(String, Vec<Self>),
    Reference { mutable: bool, target: Box<Self> },
    Tuple(Vec<Self>),
    Slice(Box<Self>),
}

impl Shape {
    fn read(ty: &syn::Type, slots: &BTreeMap<String, usize>) -> Option<Self> {
        let child = |ty: &syn::Type| Self::read(ty, slots);
        match ty {
            syn::Type::Reference(r) if r.lifetime.is_none() => Some(Self::Reference {
                mutable: r.mutability.is_some(),
                target: Box::new(child(&r.elem)?),
            }),
            syn::Type::Slice(s) => Some(Self::Slice(Box::new(child(&s.elem)?))),
            syn::Type::Tuple(t) => Some(Self::Tuple(
                t.elems.iter().map(child).collect::<Option<_>>()?,
            )),
            syn::Type::Path(path) if path.qself.is_none() && path.path.segments.len() == 1 => {
                let segment = path.path.segments.first()?;
                let name = segment.ident.to_string();
                let args = match &segment.arguments {
                    syn::PathArguments::None => {
                        if let Some(slot) = slots.get(&name) {
                            return Some(Self::Slot(*slot));
                        }
                        Vec::new()
                    }
                    syn::PathArguments::AngleBracketed(args) => args
                        .args
                        .iter()
                        .map(|arg| {
                            let syn::GenericArgument::Type(ty) = arg else {
                                return None;
                            };
                            child(ty)
                        })
                        .collect::<Option<_>>()?,
                    _ => return None,
                };
                Some(Self::Named(name, args))
            }
            _ => None,
        }
    }

    fn reference(&self, access: bool) -> Option<&Self> {
        match self {
            Self::Reference { mutable, target } if access == *mutable => Some(target),
            _ => None,
        }
    }

    fn unary(&self) -> Option<&str> {
        match self {
            Self::Named(name, args) if args == &[Self::Slot(0)] => Some(name),
            _ => None,
        }
    }

    fn word(&self) -> bool {
        matches!(self, Self::Named(name, args) if name == "usize" && args.is_empty())
    }

    /// Instantiate the actual library header, even when the Rust import
    /// has no call to the method. In particular, keep an optional reference
    /// distinct from an owning payload with the same machine representation.
    fn at(&self, element: &Type, enums: &mut EnumInstances) -> Option<Type> {
        let mut child = |shape: &Shape| shape.at(element, enums);
        match self {
            Self::Reference { mutable, target } => Some(Type::Reference {
                mutable: *mutable,
                pointee: Box::new(child(target)?),
            }),
            Self::Tuple(fields) => Some(Type::Tuple {
                components: fields.iter().map(child).collect::<Option<_>>()?,
            }),
            Self::Named(_, _) if self.word() => Some(Type::Usize),
            Self::Named(name, _) if self.unary().and_then(super::super::handle).is_some() => {
                Some(Type::Borrowed {
                    constructor: name.clone(),
                    element: Box::new(element.clone()),
                })
            }
            Self::Named(name, args) if self.unary().is_none() => {
                let arguments = args.iter().map(child).collect::<Option<_>>()?;
                enums.library(name, arguments)
            }
            _ => self.owned(element),
        }
    }

    /// An owner operation can move the type argument itself or wrap it
    /// in a constructor with a Rust representation.
    fn owned(&self, argument: &Type) -> Option<Type> {
        if *self == Self::Slot(0) {
            return Some(argument.clone());
        }
        match self.unary()? {
            "Box" => Some(Type::Box {
                pointee: Box::new(argument.clone()),
            }),
            constructor => {
                super::super::indexed_owner(constructor)?;
                Some(Type::Collection {
                    constructor: constructor.into(),
                    element: Box::new(argument.clone()),
                })
            }
        }
    }
}

pub(in crate::languages::rust::standard_library) struct Declaration {
    pub file: Name,
    pub parameters: Vec<String>,
    generics: usize,
    types: Vec<Shape>,
    result: Option<Shape>,
}

impl Declaration {
    pub(in crate::languages::rust::standard_library) fn receiver(&self) -> Option<&str> {
        match self.types.first()? {
            Shape::Reference { target, .. } => target.unary(),
            other => other.unary(),
        }
    }

    pub(super) fn read(file: Name, head: Name) -> Option<(Name, Self)> {
        let (header, _) = head.split_once('{')?;
        let (name, signature) = header.split_once('<')?;
        let signature =
            syn::parse_str::<syn::Signature>(&format!("fn interface<{signature}")).ok()?;
        let mut slots = BTreeMap::new();
        for (index, param) in signature.generics.params.iter().enumerate() {
            let syn::GenericParam::Type(param) = param else {
                return None;
            };
            if slots.insert(param.ident.to_string(), index).is_some() {
                return None;
            }
        }
        let mut parameters = Vec::new();
        let mut types = Vec::new();
        for input in &signature.inputs {
            let syn::FnArg::Typed(arg) = input else {
                return None;
            };
            let syn::Pat::Ident(binding) = arg.pat.as_ref() else {
                return None;
            };
            parameters.push(binding.ident.to_string());
            types.push(Shape::read(&arg.ty, &slots)?);
        }
        let result = match signature.output {
            syn::ReturnType::Default => None,
            syn::ReturnType::Type(_, ty) => Some(Shape::read(&ty, &slots)?),
        };
        Some((
            name,
            Self {
                file,
                parameters,
                generics: slots.len(),
                types,
                result,
            },
        ))
    }

    pub(in crate::languages::rust::standard_library) fn owner_signature(
        &self,
        argument: &Type,
    ) -> Option<(&str, Type, Type)> {
        let [parameter] = self.types.as_slice() else {
            return None;
        };
        if self.generics != 1 {
            return None;
        }
        let result = match &self.result {
            Some(ty) => ty.owned(argument)?,
            None => Type::Unit,
        };
        Some((&self.parameters[0], parameter.owned(argument)?, result))
    }

    pub(in crate::languages::rust::standard_library) fn opening_signature(
        &self,
        element: &Type,
        enums: &mut EnumInstances,
    ) -> Option<(Vec<Type>, Type)> {
        if self.generics != 1 {
            return None;
        }
        Some((
            self.types
                .iter()
                .map(|ty| ty.at(element, enums))
                .collect::<Option<_>>()?,
            self.result.as_ref()?.at(element, enums)?,
        ))
    }

    pub(super) fn cleanup(&self, owner: &str) -> bool {
        self.generics == 1
            && self.result.is_none()
            && matches!(&*self.types, [ty] if ty.unary() == Some(owner))
    }

    pub(super) fn observer(&self, owner: &str) -> bool {
        self.generics == 1
            && self.result.as_ref().is_some_and(Shape::word)
            && matches!(&*self.types, [ty] if ty.reference(false).and_then(Shape::unary) == Some(owner))
    }

    fn result_handle<'a>(&self, handles: &'a BTreeMap<Name, Handle>) -> Option<&'a Handle> {
        handles.get(self.result.as_ref()?.unary()?)
    }

    pub(super) fn forwards(&self, handles: &BTreeMap<Name, Handle>) -> bool {
        let [input] = self.types.as_slice() else {
            return false;
        };
        let (Some(source), Some(target)) = (
            input.unary().and_then(|name| handles.get(name)),
            self.result_handle(handles),
        ) else {
            return false;
        };
        self.generics == 1 && source.owner == target.owner && source.mutable == target.mutable
    }

    pub(super) fn same_receiver(
        &self,
        conversion: &Self,
        handles: &BTreeMap<Name, Handle>,
    ) -> bool {
        let (Some(handle), [receiver]) = (
            conversion.result_handle(handles),
            conversion.types.as_slice(),
        ) else {
            return false;
        };
        handle.range
            && receiver.reference(handle.mutable).and_then(Shape::unary) == Some(handle.owner)
            && self.types.first() == Some(receiver)
            && self.generics == conversion.generics
    }

    /// A descriptor uses the same inputs with a shared receiver.
    /// Only the actual opening can supply permissions for the product.
    pub(super) fn describes(&self, opening: &Self) -> bool {
        let ([view, args @ ..], [Shape::Reference { target, .. }, rest @ ..]) =
            (&*self.types, &*opening.types)
        else {
            return false;
        };
        self.generics == opening.generics
            && args == rest
            && view.reference(false) == Some(target)
            && self.result == opening.result
    }

    /// The nested method splits a half produced by this method. Its
    /// handle determines whether the parent pointer travels along too.
    pub(super) fn splits_into(
        &self,
        nested: &Self,
        half: &Self,
        end: &Self,
        nested_end: &Self,
        handles: &BTreeMap<Name, Handle>,
    ) -> bool {
        let ([owner, mid], Some(range), Some(handle)) = (
            self.types.as_slice(),
            half.result.as_ref(),
            half.result_handle(handles),
        ) else {
            return false;
        };
        let backing = handle.mutable.then_some(owner);
        handle.range
            && [self, nested, half, end, nested_end]
                .iter()
                .all(|f| f.generics == 1)
            && owner.reference(handle.mutable).and_then(Shape::unary) == Some(handle.owner)
            && mid.word()
            && matches!(&self.result, Some(Shape::Tuple(pair)) if pair.iter().eq([range, range]))
            && half.types == self.types
            && nested
                .types
                .iter()
                .eq([range, mid].into_iter().chain(backing))
            && nested.result == self.result
            && end.result.is_none()
            && end.types.iter().eq([owner, range])
            && nested_end.result.is_none()
            && nested_end
                .types
                .iter()
                .eq(backing.into_iter().chain([range]))
    }

    pub(in crate::languages::rust::standard_library) fn optional_element(
        &self,
        mutable: bool,
    ) -> bool {
        matches!(&self.result, Some(Shape::Named(name, args)) if name == "Option"
            && matches!(&**args, [item] if item.reference(mutable) == Some(&Shape::Slot(0))))
            && (self.types.len() == 1 || matches!(&*self.types, [_, index] if index.word()))
    }

    /// The companion takes the receiver and the needed prefix of the
    /// opening arguments, the result when requested,
    /// and a pre-loan receiver value for a mutable backing. A detached
    /// item can outlive its cursor and has no cursor argument at expiry.
    pub(super) fn expiry_arguments(
        &self,
        effect: Loan,
        end: &Self,
        handles: &BTreeMap<Name, Handle>,
    ) -> Option<usize> {
        let (Some(first), Some(result)) = (self.types.first(), &self.result) else {
            return None;
        };
        let handle = |ty: &Shape| ty.unary().and_then(|name| handles.get(name));
        let mut expected = self.types.iter().collect::<Vec<_>>();
        let snapshot = match effect.backing {
            Backing::Shared
                if first.reference(false).is_some()
                    || handle(first).is_some_and(|h| !h.mutable) =>
            {
                None
            }
            Backing::Inherited
                if let Some(h) = handle(first)
                    && h.mutable
                    && h.range
                    && expected
                        .last()
                        .and_then(|ty| ty.reference(true))
                        .and_then(Shape::unary)
                        == Some(h.owner) =>
            {
                None
            }
            Backing::Mutable if let Some(before) = first.reference(true) => Some(before),
            Backing::Detached | Backing::DetachedMut
                if expected.len() == 1
                    && let Some(before) = first.reference(true)
                    && let Some(h) = handle(before)
                    && !h.range
                    && h.mutable == (effect.backing == Backing::DetachedMut) =>
            {
                expected.clear();
                if h.mutable {
                    let Some(backing) = end.types.first() else {
                        return None;
                    };
                    if backing.reference(true).and_then(Shape::unary) != Some(h.owner) {
                        return None;
                    }
                    expected.push(backing);
                    Some(before)
                } else {
                    None
                }
            }
            _ => return None,
        };
        if effect.with_result {
            expected.push(result);
        }
        expected.extend(snapshot);
        // An unused index is not part of a shared projection. Keep the
        // receiver, inherited parent, result and snapshot mandatory.
        let scalars = self
            .types
            .len()
            .checked_sub(1 + usize::from(effect.backing == Backing::Inherited))?;
        let omitted = expected.len().checked_sub(end.types.len())?;
        let saved = scalars.checked_sub(omitted)?;
        if omitted > 0 {
            if !self.types[1 + saved..1 + scalars].iter().all(Shape::word) {
                return None;
            }
            expected.drain(1 + saved..1 + scalars);
        }
        (end.generics == self.generics && end.result.is_none() && end.types.iter().eq(expected))
            .then_some(saved)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn header(source: Name) -> Declaration {
        Declaration::read("", source).unwrap().1
    }

    #[test]
    fn forwarding_preserves_the_backing_and_access_mode() {
        let view = Handle {
            owner: "A",
            range: true,
            mutable: false,
        };
        let handles = BTreeMap::from([
            ("View", view),
            (
                "Cursor",
                Handle {
                    range: false,
                    ..view
                },
            ),
            (
                "Write",
                Handle {
                    mutable: true,
                    ..view
                },
            ),
            ("Other", Handle { owner: "B", ..view }),
        ]);
        assert!(header("iter<T>(v: View<T>) -> Cursor<T> {").forwards(&handles));
        for invalid in [
            "a<T>(v: View<T>) -> Write<T> {",
            "b<T>(v: View<T>) -> Other<T> {",
            "c<T>(v: View<T>) -> Cursor<u32> {",
        ] {
            assert!(!header(invalid).forwards(&handles));
        }
    }

    #[test]
    fn splitting_a_mutable_handle_keeps_its_owner_through_retirement() {
        let handles = BTreeMap::from([(
            "Half",
            Handle {
                owner: "C",
                range: true,
                mutable: true,
            },
        )]);
        let split = header("cut<T>(v: &mut C<T>, i: usize) -> (Half<T>, Half<T>) {");
        let child =
            header("again<U>(a: Half<U>, j: usize, backing: &mut C<U>) -> (Half<U>, Half<U>) {");
        let half = header("one<X>(q: &mut C<X>, i: usize) -> Half<X> {");
        let end = header("restore<E>(q: &mut C<E>, h: Half<E>) {");
        let retires = |source| split.splits_into(&child, &half, &end, &header(source), &handles);
        assert!(retires("child<A>(q: &mut C<A>, h: Half<A>) {"));
        assert!(!retires("child<A>(h: Half<A>) {"));
        assert!(!retires("child<A>(q: &mut D<A>, h: Half<A>) {"));
    }

    #[test]
    fn owner_signatures_use_the_declared_parameter_and_result() {
        let (_, header) = Declaration::read("", "make<E>(payload: E) -> Box<E> {").unwrap();
        let (name, input, boxed) = header.owner_signature(&Type::Usize).unwrap();
        assert_eq!((name, input), ("payload", Type::Usize));
        let (_, drop) = Declaration::read("", "retire<X>(old: Box<X>) {").unwrap();
        assert_eq!(
            drop.owner_signature(&Type::Usize),
            Some(("old", boxed, Type::Unit))
        );
        let (_, read) = Declaration::read("", "read<X>(item: &X) -> X {").unwrap();
        assert!(read.owner_signature(&Type::Usize).is_none());
    }

    #[test]
    fn nested_headers_keep_names_and_slots_together() {
        let (_, header) =
            Declaration::read("", "C::m<A, B>(x: C<A, B>, y: (A, Option<B>)) -> (B, A) {").unwrap();
        assert_eq!(header.parameters, ["x", "y"]);
        assert_eq!(
            header.types[0],
            Shape::Named("C".into(), vec![Shape::Slot(0), Shape::Slot(1)])
        );
        assert_eq!(
            header.types[1],
            Shape::Tuple(vec![
                Shape::Slot(0),
                Shape::Named("Option".into(), vec![Shape::Slot(1)])
            ])
        );
        assert_eq!(
            header.result,
            Some(Shape::Tuple(vec![Shape::Slot(1), Shape::Slot(0)]))
        );
    }
}
