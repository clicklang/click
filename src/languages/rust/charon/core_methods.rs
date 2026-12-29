//! Rust core methods, `a.min(b)`, `o.unwrap_or(d)` or `xs.swap(i, j)`: each
//! call is a call of an external function the importer declares once per
//! method and type, whose contract is the library's. The callee is checked
//! by identity, an inherent method of `core::num`, `str`, `Option` or `[T]`, or
//! `<T as Ord>::{min, max}`, with the signature the method has.
use super::*;

use super::super::standard_library::concrete;

impl Adapter<'_> {
    /// Resolve inherent methods by their core implementation and Ord's
    /// forwarded calls by the trait witness. A matching name alone never
    /// grants a library contract.
    pub(super) fn core_method_call(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        if callee.item_meta.is_local {
            return Ok(None);
        }
        let name = &callee.item_meta.name.name;
        let Some(a::PathElem::Ident(method, d)) = name.last() else {
            return Ok(None);
        };
        if *d != a::Disambiguator::ZERO {
            return Ok(None);
        }
        let (owner, inherent) = match (&callee.src, name.as_slice()) {
            // An inherent method, `core::num::<impl u32>::checked_add`.
            (
                a::FunSource::Normal,
                [
                    a::PathElem::Ident(core, _),
                    a::PathElem::Ident(num, _),
                    a::PathElem::Impl(a::ImplElem::Ty(receiver)),
                    _,
                ],
            ) if core == "core" && num == "num" => {
                let Ok(ty) = self.ty(&receiver.skip_binder) else {
                    return Ok(None);
                };
                if !ty.is_integer() {
                    return Ok(None);
                }
                (ty.scalar_name().expect("an integer"), true)
            }
            (
                a::FunSource::Normal,
                [
                    a::PathElem::Ident(core, _),
                    a::PathElem::Ident(module, _),
                    a::PathElem::Impl(a::ImplElem::Ty(receiver)),
                    _,
                ],
            ) if core == "core" && module == "str" && str_type(&receiver.skip_binder) => {
                // These are adapted trait calls with their own witnesses.
                if matches!(method.as_str(), "eq" | "ne" | "index") || method.starts_with("index_")
                {
                    return Ok(None);
                }
                ("str", true)
            }
            // `<u32 as Ord>::min`, the trait's own method at the type.
            (
                a::FunSource::TraitImpl {
                    trait_ref,
                    impl_ref,
                    ..
                },
                _,
            ) if matches!(method.as_str(), "min" | "max") => {
                let tr = &self.krate.trait_decls[trait_ref.id];
                let imp = &self.krate.trait_impls[impl_ref.id];
                if tr.item_meta.is_local
                    || tr.item_meta.diagnostic_item.as_deref() != Some("Ord")
                    || imp.item_meta.is_local
                {
                    return Ok(None);
                }
                let Some(receiver) = imp.impl_trait.generics.types.iter().next() else {
                    return Ok(None);
                };
                let Ok(ty) = self.ty(receiver) else {
                    return Ok(None);
                };
                if !ty.is_integer() {
                    return Ok(None);
                }
                (ty.scalar_name().expect("an integer"), false)
            }
            _ => return Ok(None),
        };
        let name = super::super::names::qualified_name([owner, method.as_str()]);
        let Some(declaration) = concrete::lookup(&name) else {
            return Ok(None);
        };
        let parameters = &declaration.parameters;
        let parse = owner == "str" && method == "parse";
        if parse && !self.u32_from_str(callee, pointer) {
            return Err(unsupported("str::parse requires core FromStr for u32"));
        }
        let pattern = !parse && owner == "str" && !callee.generics.types.is_empty();
        if pattern
            && (!self.shared_str_pattern(callee, pointer)
                || !matches!(parameters.as_slice(), [_, (_, ty)] if ty.is_str_ref()))
        {
            return Err(unsupported(&format!(
                "str::{method} requires a shared &str pattern"
            )));
        }
        // Ord's declaration uses Self. Its implementation above and the
        // instantiated operands below establish the concrete signature.
        if callee.signature.is_unsafe
            || callee.signature.is_variadic
            || callee.signature.abi != a::Abi::Rust
            || call.safety == a::CallSafety::Unsafe
            || !pointer.generics.const_generics.is_empty()
            || (inherent && !parse && !pattern && !pointer.generics.types.is_empty())
            || call.args.len() != parameters.len()
            || callee.signature.inputs.len() != parameters.len()
            || parameters.iter().enumerate().any(|(i, (_, expected))| {
                (inherent
                    && !(pattern && i == 1)
                    && self.signature_type(&callee.signature.inputs[i]).as_ref() != Ok(expected))
                    || self.signature_type(call.args[i].ty()).as_ref() != Ok(expected)
            })
            || (inherent
                && !parse
                && self.signature_type(&callee.signature.output)? != declaration.result)
            || self.signature_type(&call.dest.ty)? != declaration.result
        {
            return Err(unsupported(&format!(
                "core method `{owner}::{method}` signature"
            )));
        }
        let specification = if owner == "str" {
            name
        } else {
            format!("click::rust::{owner}::{method}")
        };
        Ok(Some(self.declare_concrete(
            callee,
            declaration,
            specification,
        )))
    }

    pub(super) fn declare_concrete(
        &self,
        callee: &a::FunDecl,
        method: &concrete::Method<'_>,
        specification: String,
    ) -> String {
        let name = &method.name;
        self.core_methods
            .borrow_mut()
            .entry(name.clone())
            .or_insert_with(|| {
                core_declaration(
                    name,
                    method.result.clone(),
                    method
                        .parameters
                        .iter()
                        .map(|(name, ty)| (name.as_str(), ty.clone())),
                    specification,
                    span(callee.item_meta.span),
                )
            });
        name.clone()
    }

    pub(super) fn register_core_method<'a>(
        &self,
        callee: &a::FunDecl,
        name: String,
        result: Type,
        parameters: impl IntoIterator<Item = (&'a str, Type)>,
        specification: String,
    ) -> String {
        let declaration = core_declaration(
            &name,
            result,
            parameters,
            specification,
            span(callee.item_meta.span),
        );
        self.core_methods
            .borrow_mut()
            .insert(name.clone(), declaration);
        name
    }

    /// Option and Result share the unwrap family. The library contract
    /// requires Some or Ok for unwrap and expect, so the panic message and
    /// Result's Debug bound need no runtime argument. Preserve the actual
    /// type argument so a by-value result also transfers its resource.
    pub(super) fn unwrap_method_call(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        let name = &callee.item_meta.name.name;
        let (module, method) = match name.as_slice() {
            [
                a::PathElem::Ident(core, _),
                a::PathElem::Ident(module, _),
                a::PathElem::Impl(a::ImplElem::Ty(_)),
                a::PathElem::Ident(method, d),
            ] if !callee.item_meta.is_local
                && matches!(callee.src, a::FunSource::Normal)
                && core == "core"
                && *d == a::Disambiguator::ZERO
                && matches!(method.as_str(), "unwrap_or" | "unwrap" | "expect") =>
            {
                (module.as_str(), method.as_str())
            }
            _ => return Ok(None),
        };
        let (name, receiver_name, unwrap, unwrap_or) = match module {
            "option" => (
                "Option",
                "o",
                super::super::standard_library::OPTION_UNWRAP,
                "click::rust::option::unwrap_or",
            ),
            "result" => (
                "Result",
                "r",
                super::super::standard_library::RESULT_UNWRAP,
                super::super::standard_library::RESULT_UNWRAP_OR,
            ),
            _ => return Ok(None),
        };
        let refused = || unsupported(&format!("core method `{name}::{method}` signature"));
        let (payload, error) = match (module, pointer.generics.types.as_raw_slice()) {
            ("option", [payload]) => (self.ty(payload)?, None),
            ("result", [ok, err]) => (self.ty(ok)?, Some(self.ty(err)?)),
            _ => return Err(refused()),
        };
        let Some(receiver) = call.args.first() else {
            return Err(refused());
        };
        let receiver = self.ty(receiver.ty())?;
        let valid_arguments = match (method, call.args.as_slice()) {
            ("unwrap", [_]) => true,
            // An unused fallback is dropped inside this library call.
            // It must satisfy the ordinary abstract drop restriction.
            ("unwrap_or", [_, default]) => self.type_argument(default.ty())? == payload,
            ("expect", [_, message]) => matches!(message.ty().kind(),
                a::TyKind::Ref(_, text, a::RefKind::Shared) if matches!(text.kind(), a::TyKind::Adt(r) if r.builtin == Some(a::BuiltinAdt::Str))),
            _ => false,
        };
        if error.as_ref().is_some_and(|ty| !ty.is_scalar())
            || callee.signature.is_unsafe
            || call.safety == a::CallSafety::Unsafe
            || !pointer.generics.const_generics.is_empty()
            || receiver
                != match &error {
                    None => self.option_enum(payload.clone())?,
                    Some(err) => self.result_enum(payload.clone(), err.clone())?,
                }
            || !valid_arguments
            || self.ty(&call.dest.ty)? != payload
        {
            return Err(refused());
        }
        let mut function = super::super::names::qualified_name([name, method]);
        for argument in std::iter::once(&payload).chain(error.as_ref()) {
            super::super::names::push_type_argument(
                &mut function,
                &argument.resource_type_name().ok_or_else(refused)?,
            );
        }
        let (default, specification) = if method == "unwrap_or" {
            (Some(("d", payload.clone())), unwrap_or)
        } else {
            (None, unwrap)
        };
        let parameters = std::iter::once((receiver_name, receiver)).chain(default);
        let function =
            self.register_core_method(callee, function, payload, parameters, specification.into());
        Ok(Some(function))
    }

    /// Both arguments must instantiate the same mutable place type. The
    /// exchange itself is specified by the generic core library contract.
    pub(super) fn mem_swap_call(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        if callee.item_meta.is_local
            || !protocol::path(&callee.item_meta.name, &["core", "mem", "swap"])
        {
            return Ok(None);
        }
        let refused = || unsupported("core function `mem::swap` signature");
        let [ty] = pointer.generics.types.as_raw_slice() else {
            return Err(refused());
        };
        if !protocol::safe_rust_call(callee, call)
            || !matches!(callee.src, a::FunSource::Normal)
            || callee.generics.types.len() != 1
            || !callee.generics.const_generics.is_empty()
            || !pointer.generics.const_generics.is_empty()
            || callee.signature.inputs.len() != 2
            || !callee.signature.inputs.iter().all(|input| {
                matches!(
                    input.kind(), a::TyKind::Ref(_, t, a::RefKind::Mut) if protocol::variable(t)
                )
            })
            || self.ty(&callee.signature.output)? != Type::Unit
            || self.ty(&call.dest.ty)? != Type::Unit
        {
            return Err(refused());
        }
        let value = self.ty(ty)?;
        let name = value.resource_type_name().ok_or_else(refused)?;
        let reference = Type::Reference {
            mutable: true,
            pointee: Box::new(value),
        };
        let [left, right] = call.args.as_slice() else {
            return Err(refused());
        };
        if self.ty(left.ty())? != reference || self.ty(right.ty())? != reference {
            return Err(refused());
        }
        let mut function = super::super::names::qualified_name(["mem", "swap"]);
        super::super::names::push_type_argument(&mut function, &name);
        Ok(Some(self.register_core_method(
            callee,
            function,
            Type::Unit,
            [("x", reference.clone()), ("y", reference)],
            "mem::swap".into(),
        )))
    }

    /// Resolve the library method at its actual payload. Keep the call
    /// through the mutable reference, including when the payload owns data.
    pub(super) fn option_take_method_call(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        let [
            a::PathElem::Ident(core, d0),
            a::PathElem::Ident(module, d1),
            a::PathElem::Impl(a::ImplElem::Ty(implemented)),
            a::PathElem::Ident(method, d2),
        ] = callee.item_meta.name.name.as_slice()
        else {
            return Ok(None);
        };
        if core != "core" || module != "option" || method != "take" {
            return Ok(None);
        }
        let refused = || unsupported("core method `Option::take` signature");
        let option_of_parameter = |ty: &a::Ty| self.option_of(ty, protocol::variable);
        if !d0.is_zero()
            || !d1.is_zero()
            || !d2.is_zero()
            || callee.item_meta.is_local
            || !protocol::safe_rust_call(callee, call)
            || !matches!(callee.src, a::FunSource::Normal)
            || !option_of_parameter(&implemented.skip_binder)
            || callee.generics.types.len() != 1
            || !callee.generics.const_generics.is_empty()
            || !pointer.generics.const_generics.is_empty()
            || !matches!(callee.signature.inputs.as_slice(), [input]
                if matches!(input.kind(), a::TyKind::Ref(_, pointee, a::RefKind::Mut)
                    if option_of_parameter(pointee)))
            || !option_of_parameter(&callee.signature.output)
        {
            return Err(refused());
        }
        let [payload] = pointer.generics.types.as_raw_slice() else {
            return Err(refused());
        };
        let payload = self.ty(payload)?;
        let type_name = payload.resource_type_name().ok_or_else(refused)?;
        let option = self.option_enum(payload)?;
        let reference = Type::Reference {
            mutable: true,
            pointee: Box::new(option.clone()),
        };
        let [argument] = call.args.as_slice() else {
            return Err(refused());
        };
        if self.ty(argument.ty())? != reference || self.ty(&call.dest.ty)? != option {
            return Err(refused());
        }
        let mut function = super::super::names::qualified_name(["Option", "take"]);
        super::super::names::push_type_argument(&mut function, &type_name);
        let function = self.register_core_method(
            callee,
            function,
            option,
            [("o", reference)],
            super::super::standard_library::OPTION_TAKE.into(),
        );
        Ok(Some(function))
    }

    /// The external function a call of `<[T]>::swap` calls, declared once
    /// per element type: its contract, which the library supplies, owns the
    /// slice and exchanges two of its elements.
    pub(super) fn slice_method_call(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        let name = &callee.item_meta.name.name;
        let identity = !callee.item_meta.is_local
            && matches!(callee.src, a::FunSource::Normal)
            && matches!(name.as_slice(), [
                a::PathElem::Ident(core, _),
                a::PathElem::Ident(slice, _),
                a::PathElem::Impl(a::ImplElem::Ty(_)),
                a::PathElem::Ident(method, d),
            ] if core == "core" && slice == "slice" && method == "swap" && *d == a::Disambiguator::ZERO);
        if !identity {
            return Ok(None);
        }
        let [element] = pointer.generics.types.as_raw_slice() else {
            return Err(unsupported("core method `<[T]>::swap` instance"));
        };
        let element = self.ty(element)?;
        let [slice, a, b] = call.args.as_slice() else {
            return Err(unsupported("core method `<[T]>::swap` arity"));
        };
        let slice = self.ty(slice.ty())?;
        let mutable_slice = slice.as_slice_ref() == Some((&element, true));
        if !element.is_integer()
            || !mutable_slice
            || callee.signature.is_unsafe
            || call.safety == a::CallSafety::Unsafe
            || !pointer.generics.const_generics.is_empty()
            || self.ty(a.ty())? != Type::Usize
            || self.ty(b.ty())? != Type::Usize
            || self.ty(&call.dest.ty)? != Type::Unit
        {
            return Err(unsupported("core method `<[T]>::swap` signature"));
        }
        let type_name = element.scalar_name().expect("an integer");
        let mut function = super::super::names::qualified_name(["slice", "swap"]);
        super::super::names::push_type_argument(&mut function, type_name);
        let function = self.register_core_method(
            callee,
            function,
            Type::Unit,
            [("s", slice), ("a", Type::Usize), ("b", Type::Usize)],
            super::super::standard_library::SLICE_SWAP.into(),
        );
        Ok(Some(function))
    }
}
