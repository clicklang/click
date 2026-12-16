//! Rust `str` methods: each
//! call is a call of an external function the importer declares once per
//! method, whose contract is the library's
//! (`library/rust/str.interface.click`). A `&str` is read as a shared slice
//! of its bytes ([`Adapter::ty`]), so the contracts state the methods over
//! the string slice the parameter receives. The callee is checked by
//! identity and signature, including the implementation witness for a
//! trait method.
use super::*;

pub(super) fn shared_str(ty: &a::Ty) -> bool {
    matches!(ty.kind(), a::TyKind::Ref(_, inner, a::RefKind::Shared) if str_type(inner))
}

/// The shared auto-borrow `&&str` used by reference comparison.
pub(super) fn shared_str_reference(ty: &a::Ty) -> bool {
    matches!(ty.kind(), a::TyKind::Ref(_, inner, a::RefKind::Shared)
        if matches!(inner.kind(), a::TyKind::Ref(_, ty, a::RefKind::Shared) if str_type(ty)))
}

impl Adapter<'_> {
    /// Check parse's generic Result<F, F::Err> and the selected FromStr
    /// implementation. The caller also checks the concrete destination.
    pub(super) fn u32_from_str(&self, callee: &a::FunDecl, pointer: &a::FnPtr) -> bool {
        let Some((ok, err)) = self.result_payloads(&callee.signature.output) else {
            return false;
        };
        let a::TyKind::TraitType(tr, assoc, _) = err.kind() else {
            return false;
        };
        let a::TraitRefKind::Clause(a::DeBruijnVar::Bound(depth, clause)) = &tr.kind else {
            return false;
        };
        let Some(declared) = callee.generics.trait_clauses.get(*clause) else {
            return false;
        };
        let Some(bound) = pointer.generics.trait_refs.get(*clause) else {
            return false;
        };
        let a::TraitRefKind::TraitImpl(witness) = &bound.kind else {
            return false;
        };
        let Some(imp) = self.krate.trait_impls.get(witness.id) else {
            return false;
        };
        let id = tr.trait_id();
        let u32_arg = |args: &a::GenericArgs| matches!(args.types.as_raw_slice(), [ty] if self.ty(ty) == Ok(Type::U32));
        protocol::variable(ok)
            && depth.index == 0
            && assoc.index() == 0
            && callee.generics.types.len() == 1
            && callee.generics.const_generics.is_empty()
            && callee.generics.trait_clauses.len() == pointer.generics.trait_refs.len()
            && declared.trait_.skip_binder.id == id
            && matches!(declared.trait_.skip_binder.generics.types.as_raw_slice(), [ty] if matches!(ty.kind(), a::TyKind::TypeVar(a::DeBruijnVar::Bound(depth, id)) if depth.index == 1 && id.index() == 0))
            && self.krate.trait_decls.get(id).is_some_and(|decl| {
                !decl.item_meta.is_local
                    && protocol::path(&decl.item_meta.name, &["core", "str", "traits", "FromStr"])
            })
            && u32_arg(&pointer.generics)
            && bound.trait_decl_ref.skip_binder.id == id
            && u32_arg(&bound.trait_decl_ref.skip_binder.generics)
            && !imp.item_meta.is_local
            && !imp.is_negative
            && !imp.is_unsafe
            && imp.impl_trait.id == id
            && u32_arg(&imp.impl_trait.generics)
            && imp.types.get(*assoc).is_some_and(|err| {
                let a::TyKind::Adt(r) = err.skip_binder.value.kind() else {
                    return false;
                };
                self.enums
                    .get(&r.id)
                    .is_some_and(|name| name == "ParseIntError")
                    && !self.krate.type_decls[r.id].item_meta.is_local
            })
    }

    /// A concrete &str pattern on an inherent generic str method. Check
    /// the Pattern witness as well as the instantiated argument type.
    pub(super) fn shared_str_pattern(&self, callee: &a::FunDecl, pointer: &a::FnPtr) -> bool {
        let [pattern] = pointer.generics.types.as_raw_slice() else {
            return false;
        };
        if !shared_str(pattern)
            || callee.generics.types.len() != 1
            || !callee.generics.const_generics.is_empty()
            || !matches!(callee.signature.inputs.as_slice(), [s, p] if shared_str(s) && protocol::variable(p))
            || callee.generics.trait_clauses.len() != pointer.generics.trait_refs.len()
        {
            return false;
        }
        // The method's type parameter is one binder farther out in
        // the trait clause than in the function signature.
        let is_parameter = |ty: &a::Ty| {
            matches!(ty.kind(), a::TyKind::TypeVar(a::DeBruijnVar::Bound(depth, id))
                if depth.index == 1 && id.index() == 0)
        };
        let mut witnesses = callee
            .generics
            .trait_clauses
            .iter()
            .zip(pointer.generics.trait_refs.iter());
        witnesses.any(|(clause, bound)| {
            let declared = &clause.trait_.skip_binder;
            let actual = &bound.trait_decl_ref.skip_binder;
            let a::TraitRefKind::TraitImpl(witness) = &bound.kind else {
                return false;
            };
            let Some(imp) = self.krate.trait_impls.get(witness.id) else {
                return false;
            };
            declared.id == actual.id
                && self.krate.trait_decls.get(actual.id).is_some_and(|tr| {
                    !tr.item_meta.is_local
                        && protocol::path(
                            &tr.item_meta.name,
                            &["core", "str", "pattern", "Pattern"],
                        )
                })
                && matches!(declared.generics.types.as_raw_slice(), [ty] if is_parameter(ty))
                && matches!(actual.generics.types.as_raw_slice(), [ty] if shared_str(ty))
                && !imp.item_meta.is_local
                && !imp.is_negative
                && !imp.is_unsafe
                && imp.impl_trait.id == actual.id
                && matches!(imp.impl_trait.generics.types.as_raw_slice(), [ty] if shared_str(ty))
        })
    }

    /// The external function a call of `callee` calls when it is a `str`
    /// method the library specifies, declared once per method.
    pub(super) fn str_method_call(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        self.str_comparison(callee, pointer, call)?
            .map(|method| self.adapted_str_method(callee, method, 2, Type::Bool))
            .transpose()
    }

    /// Trait adapters have already checked the compiler signature. Check
    /// the normalized operands against the same registry as inherent calls.
    pub(super) fn adapted_str_method(
        &self,
        callee: &a::FunDecl,
        method: &str,
        arity: usize,
        result: Type,
    ) -> Result<String, String> {
        let name = super::super::names::qualified_name(["str", method]);
        let declaration = super::super::standard_library::concrete::lookup(&name)
            .ok_or_else(|| unsupported("missing string trait interface"))?;
        if declaration.result != result
            || declaration.parameters.len() != arity
            || declaration
                .parameters
                .iter()
                .enumerate()
                .any(|(i, (_, ty))| {
                    if i == 0 || result == Type::Bool {
                        *ty != Type::StrSlice
                    } else {
                        *ty != Type::Usize
                    }
                })
        {
            return Err(unsupported("string trait interface signature"));
        }
        Ok(self.declare_concrete(callee, declaration, name))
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

    /// Resolve Index<I> for str and its concrete core SliceIndex<str>
    /// witness. A user implementation can have completely different effects.
    pub(super) fn str_index(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<&'static str>, String> {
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
            a::PathElem::Ident(module, _),
            a::PathElem::Ident(traits, _),
            a::PathElem::Impl(a::ImplElem::Trait(id)),
            a::PathElem::Ident(method, d),
        ] = callee.item_meta.name.name.as_slice()
        else {
            return Ok(None);
        };
        if callee.item_meta.is_local
            || core != "core"
            || module != "str"
            || traits != "traits"
            || method != "index"
            || !d.is_zero()
        {
            return Ok(None);
        }
        let refused = || unsupported("standard string range index identity/signature");
        let [receiver, range] = call.args.as_slice() else {
            return Err(refused());
        };
        let kind = self.string_range(range.ty()).ok_or_else(refused)?;
        let tr = self
            .krate
            .trait_decls
            .get(trait_ref.id)
            .ok_or_else(refused)?;
        let imp = self
            .krate
            .trait_impls
            .get(impl_ref.id)
            .ok_or_else(refused)?;
        let bound = pointer
            .generics
            .trait_refs
            .iter()
            .nth(1)
            .ok_or_else(refused)?;
        let a::TraitRefKind::TraitImpl(witness) = &bound.kind else {
            return Err(refused());
        };
        let concrete = self.krate.trait_impls.get(witness.id).ok_or_else(refused)?;
        let slice = self
            .krate
            .trait_decls
            .get(concrete.impl_trait.id)
            .ok_or_else(refused)?;
        if *id != impl_ref.id
            || tr.item_meta.is_local
            || !protocol::path(&tr.item_meta.name, &["core", "ops", "index", "Index"])
            || imp.item_meta.is_local
            || imp.is_negative
            || imp.is_unsafe
            || imp.impl_trait.id != trait_ref.id
            || imp.item_meta.name.name != callee.item_meta.name.name[..4]
            || imp.impl_trait.generics.types.len() != 2
            || !str_type(&imp.impl_trait.generics.types[0])
            || tr
                .methods
                .get(*item_id)
                .is_none_or(|m| m.skip_binder.name.0 != "index")
            || slice.item_meta.is_local
            || !protocol::path(
                &slice.item_meta.name,
                &["core", "slice", "index", "SliceIndex"],
            )
            || concrete.item_meta.is_local
            || concrete.is_negative
            || !concrete.is_unsafe
            || bound.trait_decl_ref.skip_binder.id != concrete.impl_trait.id
            || concrete.impl_trait.generics.types.len() != 2
            || self.string_range(&concrete.impl_trait.generics.types[0]) != Some(kind)
            || !str_type(&concrete.impl_trait.generics.types[1])
            || pointer.generics.types.len() != 1
            || self.string_range(&pointer.generics.types[0]) != Some(kind)
            || !pointer.generics.const_generics.is_empty()
            || callee.signature.is_unsafe
            || callee.signature.is_variadic
            || callee.signature.abi != a::Abi::Rust
            || call.safety == a::CallSafety::Unsafe
            || !matches!(callee.signature.inputs.as_slice(), [s,i] if shared_str(s) && protocol::variable(i))
            || !shared_str(receiver.ty())
            || !shared_str(&call.dest.ty)
        {
            return Err(refused());
        }
        Ok(Some(kind))
    }
}
