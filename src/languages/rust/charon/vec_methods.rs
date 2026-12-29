//! Each method names an instance of the library contract at the
//! compiler's element type. The contract supplies its ownership and
//! sequence effects.
//! Index and IndexMut return ordinary Rust references. Keep every MIR
//! reborrow, dereference and call through the returned reference.
use super::*;

/// Bind the source method to its library parameter names. The ordinary
/// contract signature check compares the instantiated input and result types.
const METHODS: &[(&str, &[&str])] = &[
    ("new", &[]),
    ("with_capacity", &["capacity"]),
    ("push", &["v", "x"]),
    ("pop", &["v"]),
    ("remove", &["v", "index"]),
    ("len", &["v"]),
    ("index", &["v", "i"]),
    ("index_mut", &["v", "i"]),
];

impl Adapter<'_> {
    /// The `Vec` method a call of `callee` is, when it is one the library
    /// specifies: an inherent method of `alloc::vec::Vec`, or one of its
    /// `core::ops::Index` and `core::ops::IndexMut` implementations.
    fn vec_method(&self, callee: &a::FunDecl) -> Option<(&'static str, &'static [&'static str])> {
        if callee.item_meta.is_local {
            return None;
        }
        let [
            a::PathElem::Ident(alloc, _),
            a::PathElem::Ident(vec, _),
            a::PathElem::Impl(implementation),
            a::PathElem::Ident(method, d),
        ] = callee.item_meta.name.name.as_slice()
        else {
            return None;
        };
        if alloc != "alloc" || vec != "vec" || *d != a::Disambiguator::ZERO {
            return None;
        }
        let &(method, parameters) = METHODS.iter().find(|(known, _)| *known == method)?;
        match (implementation, &callee.src) {
            (a::ImplElem::Ty(receiver), a::FunSource::Normal) => {
                (!matches!(method, "index" | "index_mut")
                    && self.vec_element(&receiver.skip_binder).is_some())
                .then_some((method, parameters))
            }
            (_, a::FunSource::TraitImpl { trait_ref, .. })
                if matches!(method, "index" | "index_mut") =>
            {
                let name = if method == "index" {
                    "Index"
                } else {
                    "IndexMut"
                };
                let index = &self.krate.trait_decls[trait_ref.id];
                (!index.item_meta.is_local
                    && protocol::path(&index.item_meta.name, &["core", "ops", "index", name]))
                .then_some((method, parameters))
            }
            _ => None,
        }
    }

    /// The external function a call of `callee` calls when it is a `Vec`
    /// method the library specifies, declared once per method and element
    /// type.
    pub(super) fn vec_method_call(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        let Some((method, names)) = self.vec_method(callee) else {
            return Ok(None);
        };
        let refused = || unsupported(&format!("`Vec::{method}` signature"));
        if !protocol::safe_rust_call(callee, call)
            || names.len() != call.args.len()
            || !pointer.generics.const_generics.is_empty()
        {
            return Err(refused());
        }
        let arguments = call
            .args
            .iter()
            .map(|argument| self.ty(argument.ty()))
            .collect::<Result<Vec<_>, _>>()?;
        let destination = self.ty(&call.dest.ty)?;
        let element = if matches!(method, "index" | "index_mut") {
            // The trait takes T, the index I and the allocator. Its
            // associated Output is T only at an element index (usize).
            let [ty, index, _] = pointer.generics.types.as_raw_slice() else {
                return Err(refused());
            };
            let element = self.collection_element(ty)?;
            let mutable = method == "index_mut";
            let [
                Type::Reference {
                    mutable: receiver,
                    pointee,
                },
                Type::Usize,
            ] = arguments.as_slice()
            else {
                return Err(refused());
            };
            if *receiver != mutable
                || !matches!(pointee.as_ref(), Type::Vec { element: inner } if **inner == element)
                || self.ty(index)? != Type::Usize
                || !matches!(&destination, Type::Reference { mutable: result, pointee } if *result == mutable && **pointee == element)
            {
                return Err(refused());
            }
            element
        } else {
            // The inherent impl binds its element first. Check both ends
            // of the call against the compiler's instantiated declaration.
            let ty = pointer.generics.types.iter().next().ok_or_else(refused)?;
            let element = self.collection_element(ty)?;
            let (inputs, output) = self.signature_types_at(callee, &[Some(element.clone())])?;
            if inputs != arguments || output != destination {
                return Err(refused());
            }
            element
        };
        let element_name = element.resource_type_name().ok_or_else(refused)?;
        let mut function = super::super::names::qualified_name(["Vec", method]);
        super::super::names::push_type_argument(&mut function, &element_name);
        let function = self.register_core_method(
            callee,
            function,
            destination,
            names.iter().copied().zip(arguments),
            format!("{}{method}", super::super::standard_library::VEC),
        );
        Ok(Some(function))
    }
}

pub(super) fn native_receiver(function: &out::Function) -> bool {
    matches!(
        function.core_method.as_deref(),
        Some("Vec::deref" | "Vec::deref_mut")
    ) && function.return_type.as_slice_ref().is_some()
}

impl Adapter<'_> {
    /// Rust selects these vector methods through an implicit slice receiver.
    /// Only the element form of SliceIndex (usize) returns Option<&T>.
    pub(super) fn optional_vec_method(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        let [
            a::PathElem::Ident(root, _),
            a::PathElem::Ident(module, _),
            a::PathElem::Impl(a::ImplElem::Ty(_)),
            a::PathElem::Ident(method, d),
        ] = callee.item_meta.name.name.as_slice()
        else {
            return Ok(None);
        };
        if callee.item_meta.is_local
            || root != "core"
            || module != "slice"
            || *d != a::Disambiguator::ZERO
            || !matches!(
                method.as_str(),
                "get" | "get_mut" | "first" | "last" | "first_mut" | "last_mut"
            )
        {
            return Ok(None);
        }
        let refused = || unsupported("optional vector element signature");
        let indexed = matches!(method.as_str(), "get" | "get_mut");
        let mutable = method.ends_with("_mut");
        let arity = if indexed { 2 } else { 1 };
        if !protocol::safe_rust_call(callee, call)
            || !matches!(callee.src, a::FunSource::Normal)
            || !pointer.generics.const_generics.is_empty()
            || pointer.generics.types.len() != arity
            || callee.generics.types.len() != arity
            || call.args.len() != arity
            || callee.signature.inputs.len() != arity
        {
            return Err(refused());
        }
        let kind = if mutable {
            a::RefKind::Mut
        } else {
            a::RefKind::Shared
        };
        let slice = |ty: &a::Ty| {
            matches!(ty.kind(), a::TyKind::Ref(_, target, k) if *k == kind &&
            matches!(target.kind(), a::TyKind::Slice(t, _) if protocol::variable(t)))
        };
        if !slice(&callee.signature.inputs[0])
            || (indexed && !protocol::bound_type(&callee.signature.inputs[1], 0, 1))
            || !self.option_of(&callee.signature.output, |payload| {
                let a::TyKind::Ref(_, ty, k) = payload.kind() else { return false; };
                *k == kind && if indexed {
                    matches!(ty.kind(), a::TyKind::TraitType(tr, id, _) if id.index()==0
                        && self.krate.trait_decls.get(tr.trait_id()).is_some_and(|t|
                            protocol::path(&t.item_meta.name, &["core","slice","index","SliceIndex"])))
                } else { protocol::variable(ty) }
            }) {
            return Err(refused());
        }
        let element = self.type_argument(&pointer.generics.types[0])?;
        let receiver = self.ty(call.args[0].ty())?;
        if !(matches!(&receiver, Type::Borrowed {constructor, element: e}
            if constructor == (if mutable { "SliceMut" } else { "SliceRef" }) && **e == element)
            || receiver.as_slice_ref() == Some((&element,mutable)))
            || (indexed && (self.ty(&pointer.generics.types[1])? != Type::Usize || self.ty(call.args[1].ty())? != Type::Usize))
            || !self.option_of(&call.dest.ty, |payload| matches!(payload.kind(), a::TyKind::Ref(_, ty, kind) if (*kind == a::RefKind::Mut) == mutable && self.ty(ty).ok().as_ref() == Some(&element))) {
            return Err(refused());
        }
        let mut name = super::super::names::qualified_name(["Vec", method.as_str()]);
        super::super::names::push_type_argument(
            &mut name,
            &element.resource_type_name().ok_or_else(refused)?,
        );
        let v = Type::Reference {
            mutable,
            pointee: Box::new(Type::Vec {
                element: Box::new(element),
            }),
        };
        Ok(Some(self.register_core_method(
            callee,
            name,
            self.ty(&call.dest.ty)?,
            [("v", v), ("i", Type::Usize)].into_iter().take(arity),
            format!("Vec::{method}"),
        )))
    }
}
