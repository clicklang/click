//! Rust `str` methods: each
//! call is a call of an external function the importer declares once per
//! method, whose contract is the library's
//! (`library/rust/str.interface.click`). A `&str` is read as a shared slice
//! of its bytes ([`Adapter::ty`]), so the contracts state the methods over
//! the string slice the parameter receives. The callee is checked by
//! identity, an inherent method of `core::str`, with the signature the
//! method has.
use super::*;

/// The shared auto-borrow `&&str` used by reference comparison.
pub(super) fn shared_str_reference(ty: &a::Ty) -> bool {
    matches!(ty.kind(), a::TyKind::Ref(_, inner, a::RefKind::Shared)
        if matches!(inner.kind(), a::TyKind::Ref(_, ty, a::RefKind::Shared) if str_type(ty)))
}

impl Adapter<'_> {
    /// The external function a call of `callee` calls when it is a `str`
    /// method the library specifies, declared once per method.
    pub(super) fn str_method_call(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        if let Some(method) = self.str_comparison(callee, pointer, call)? {
            return Ok(Some(self.declare_str_method(
                callee,
                method,
                Type::Bool,
                &[("left", Type::StrSlice), ("right", Type::StrSlice)],
            )));
        }
        let name = &callee.item_meta.name.name;
        let method = match name.as_slice() {
            [
                a::PathElem::Ident(core, _),
                a::PathElem::Ident(module, _),
                a::PathElem::Impl(a::ImplElem::Ty(_)),
                a::PathElem::Ident(method, d),
            ] if !callee.item_meta.is_local
                && matches!(callee.src, a::FunSource::Normal)
                && core == "core"
                && module == "str"
                && *d == a::Disambiguator::ZERO =>
            {
                method.as_str()
            }
            _ => return Ok(None),
        };
        let Some(result) = super::super::standard_library::str_method_result(method) else {
            return Ok(None);
        };
        let parameters: &[(&str, Type)] = match method {
            "is_char_boundary" => &[("s", Type::StrSlice), ("index", Type::Usize)],
            "eq" | "ne" => return Ok(None), // Only through the PartialEq witness above.
            _ => &[("s", Type::StrSlice)],
        };
        // Adapter::ty also represents &[u8] as a byte slice. Check the
        // actual str type before granting Rust's UTF-8 guarantee.
        let matches_parameter = |ty: &a::Ty, expected: &Type| match expected {
            Type::StrSlice => {
                matches!(ty.kind(), a::TyKind::Ref(_, inner, a::RefKind::Shared) if str_type(inner))
            }
            _ => self.ty(ty).as_ref() == Ok(expected),
        };
        if callee.signature.is_unsafe
            || callee.signature.is_variadic
            || callee.signature.abi != a::Abi::Rust
            || call.safety == a::CallSafety::Unsafe
            || !pointer.generics.types.is_empty()
            || !pointer.generics.const_generics.is_empty()
            || call.args.len() != parameters.len()
            || callee.signature.inputs.len() != parameters.len()
            || parameters.iter().enumerate().any(|(i, (_, expected))| {
                !matches_parameter(&callee.signature.inputs[i], expected)
                    || !matches_parameter(call.args[i].ty(), expected)
            })
            || self.ty(&call.dest.ty)? != result
        {
            return Err(unsupported(&format!(
                "core method `str::{method}` signature"
            )));
        }
        Ok(Some(
            self.declare_str_method(callee, method, result, parameters),
        ))
    }

    /// Rust resolves comparisons of two shared string slices through
    /// core's forwarding PartialEq implementation for shared references.
    /// Check both that implementation and its concrete str witness.
    fn str_comparison<'b>(
        &self,
        callee: &'b a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<&'b str>, String> {
        let a::FunSource::TraitImpl {
            trait_ref,
            impl_ref,
            item_id,
            ..
        } = &callee.src
        else {
            return Ok(None);
        };
        let [
            a::PathElem::Ident(core, _),
            a::PathElem::Ident(cmp, _),
            a::PathElem::Ident(impls, _),
            a::PathElem::Impl(a::ImplElem::Trait(id)),
            a::PathElem::Ident(method, d),
        ] = callee.item_meta.name.name.as_slice()
        else {
            return Ok(None);
        };
        if callee.item_meta.is_local
            || core != "core"
            || cmp != "cmp"
            || impls != "impls"
            || *id != impl_ref.id
            || *d != a::Disambiguator::ZERO
            || !matches!(method.as_str(), "eq" | "ne")
            || pointer.generics.types.len() != 2
            || !pointer.generics.types.iter().all(str_type)
        {
            return Ok(None);
        }
        let refused = || unsupported("standard PartialEq for shared string slices");
        let tr = self
            .krate
            .trait_decls
            .get(trait_ref.id)
            .ok_or_else(refused)?;
        let imp = self.krate.trait_impls.get(*id).ok_or_else(refused)?;
        let bound = pointer
            .generics
            .trait_refs
            .iter()
            .next()
            .ok_or_else(refused)?;
        let a::TraitRefKind::TraitImpl(witness) = &bound.kind else {
            return Err(refused());
        };
        let concrete = self.krate.trait_impls.get(witness.id).ok_or_else(refused)?;
        let implementation = |imp: &a::TraitImpl| {
            !imp.item_meta.is_local
                && !imp.is_negative
                && !imp.is_unsafe
                && matches!(imp.src, a::TraitImplSource::Normal)
                && imp.impl_trait.id == trait_ref.id
        };
        if tr.item_meta.is_local
            || tr.item_meta.diagnostic_item.as_deref() != Some("PartialEq")
            || !protocol::path(&tr.item_meta.name, &["core", "cmp", "PartialEq"])
            || !implementation(imp)
            || !implementation(concrete)
            || imp.item_meta.name.name != callee.item_meta.name.name[..4]
            || item_id.index() != usize::from(method == "ne")
            || bound.trait_decl_ref.skip_binder.id != trait_ref.id
            || concrete.impl_trait.generics.types.len() != 2
            || !concrete.impl_trait.generics.types.iter().all(str_type)
            || callee.signature.is_unsafe
            || callee.signature.is_variadic
            || callee.signature.abi != a::Abi::Rust
            || call.safety == a::CallSafety::Unsafe
            || !pointer.generics.const_generics.is_empty()
            || callee.generics.types.len() != 2
            || callee.signature.inputs.len() != 2
            || !callee.signature.inputs.iter().enumerate().all(|(index, input)| {
                matches!(input.kind(), a::TyKind::Ref(_, inner, a::RefKind::Shared)
                    if matches!(inner.kind(), a::TyKind::Ref(_, parameter, a::RefKind::Shared)
                        if matches!(parameter.kind(), a::TyKind::TypeVar(a::DeBruijnVar::Bound(depth, id))
                            if depth.index == 0 && id.index() == index)))
            })
            || call.args.len() != 2
            || self.ty(&callee.signature.output)? != Type::Bool
            || self.ty(&call.dest.ty)? != Type::Bool
            || !call.args.iter().all(|arg| shared_str_reference(arg.ty()))
        {
            return Err(refused());
        }
        Ok(Some(method.as_str()))
    }

    fn declare_str_method(
        &self,
        callee: &a::FunDecl,
        method: &str,
        result: Type,
        parameters: &[(&str, Type)],
    ) -> String {
        let name = super::super::names::qualified_name(["str", method]);
        self.core_methods.borrow_mut().insert(
            name.clone(),
            out::Function {
                sites: Vec::new(),
                name: name.clone(),
                return_type: result,
                parameters: parameters
                    .iter()
                    .map(|(parameter, ty)| out::Place {
                        name: (*parameter).into(),
                        value_type: ty.clone(),
                        span: span(callee.item_meta.span),
                    })
                    .collect(),
                body: vec![],
                mir: None,
                external: true,
                captures: 0,
                implements: None,
                instance_of: None,
                core_method: Some(name.clone()),
                span: span(callee.item_meta.span),
            },
        );
        name
    }
}
