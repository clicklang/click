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
            let element = self.type_argument(ty)?;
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
            let element = self.type_argument(ty)?;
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
