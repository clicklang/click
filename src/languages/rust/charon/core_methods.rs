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
                || !matches!(parameters.as_slice(), [_, (_, Type::StrSlice)]))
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
            .or_insert_with(|| out::Function {
                sites: Vec::new(),
                name: name.clone(),
                return_type: method.result.clone(),
                parameters: method
                    .parameters
                    .iter()
                    .map(|(parameter, ty)| out::Place {
                        name: parameter.clone().into(),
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
                core_method: Some(specification),
                span: span(callee.item_meta.span),
            });
        name.clone()
    }

    /// Scalar Option and Result share the unwrap family. The library
    /// contract requires Some or Ok for unwrap and expect, so the panic
    /// message and Result's Debug bound need no runtime argument.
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
            ("unwrap_or", [_, default]) => self.ty(default.ty())? == payload,
            ("expect", [_, message]) => matches!(message.ty().kind(),
                a::TyKind::Ref(_, text, a::RefKind::Shared) if matches!(text.kind(), a::TyKind::Adt(r) if r.builtin == Some(a::BuiltinAdt::Str))),
            _ => false,
        };
        if !payload.is_scalar()
            || error.as_ref().is_some_and(|ty| !ty.is_scalar())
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
                argument.scalar_name().expect("a scalar"),
            );
        }
        let parameter = |name: &str, value_type: Type| out::Place {
            name: name.into(),
            value_type,
            span: span(callee.item_meta.span),
        };
        let receiver = parameter(receiver_name, receiver);
        let (parameters, specification) = if method == "unwrap_or" {
            (vec![receiver, parameter("d", payload.clone())], unwrap_or)
        } else {
            (vec![receiver], unwrap)
        };
        self.core_methods.borrow_mut().insert(
            function.clone(),
            out::Function {
                sites: Vec::new(),
                name: function.clone(),
                return_type: payload,
                parameters,
                body: vec![],
                mir: None,
                external: true,
                captures: 0,
                implements: None,
                instance_of: None,
                core_method: Some(specification.into()),
                span: span(callee.item_meta.span),
            },
        );
        Ok(Some(function))
    }

    /// The external function a call of `Option::<T>::take` on an option
    /// of a scalar calls, declared once per payload type: the library's
    /// `Option::take<T>`, which takes the option through its reference and
    /// leaves `None`.
    pub(super) fn option_take_method_call(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        let identity = !callee.item_meta.is_local
            && matches!(callee.src, a::FunSource::Normal)
            && matches!(callee.item_meta.name.name.as_slice(), [
                a::PathElem::Ident(core, _),
                a::PathElem::Ident(option, _),
                a::PathElem::Impl(a::ImplElem::Ty(_)),
                a::PathElem::Ident(method, d),
            ] if core == "core" && option == "option" && method == "take"
                && *d == a::Disambiguator::ZERO);
        if !identity {
            return Ok(None);
        }
        let refused = || unsupported("core method `Option::take` signature");
        let [payload] = pointer.generics.types.as_raw_slice() else {
            return Err(refused());
        };
        let payload = self.ty(payload)?;
        if !payload.is_scalar() {
            return Ok(None);
        }
        let option = self.option_enum(payload.clone())?;
        let type_name = payload.scalar_name().expect("a scalar");
        let reference = Type::Reference {
            mutable: true,
            pointee: Box::new(option.clone()),
        };
        let [argument] = call.args.as_slice() else {
            return Err(refused());
        };
        if callee.signature.is_unsafe
            || call.safety == a::CallSafety::Unsafe
            || !pointer.generics.const_generics.is_empty()
            || self.ty(argument.ty())? != reference
            || self.ty(&call.dest.ty)? != option
        {
            return Err(refused());
        }
        let mut function = super::super::names::qualified_name(["Option", "take"]);
        super::super::names::push_type_argument(&mut function, type_name);
        self.core_methods.borrow_mut().insert(
            function.clone(),
            out::Function {
                sites: Vec::new(),
                name: function.clone(),
                return_type: option,
                parameters: vec![out::Place {
                    name: "o".into(),
                    value_type: reference,
                    span: span(callee.item_meta.span),
                }],
                body: vec![],
                mir: None,
                external: true,
                captures: 0,
                implements: None,
                instance_of: None,
                core_method: Some(super::super::standard_library::OPTION_TAKE.into()),
                span: span(callee.item_meta.span),
            },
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
        let mutable_slice = match &slice {
            Type::ScalarSlice {
                element: e,
                mutable: true,
            } => **e == element,
            Type::ByteSlice { mutable: true } => element == Type::U8,
            _ => false,
        };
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
        let parameter = |name: &str, value_type: Type| out::Place {
            name: name.into(),
            value_type,
            span: span(callee.item_meta.span),
        };
        self.core_methods.borrow_mut().insert(
            function.clone(),
            out::Function {
                sites: Vec::new(),
                name: function.clone(),
                return_type: Type::Unit,
                parameters: vec![
                    parameter("s", slice),
                    parameter("a", Type::Usize),
                    parameter("b", Type::Usize),
                ],
                body: vec![],
                mir: None,
                external: true,
                captures: 0,
                implements: None,
                instance_of: None,
                core_method: Some(super::super::standard_library::SLICE_SWAP.into()),
                span: span(callee.item_meta.span),
            },
        );
        Ok(Some(function))
    }
}
