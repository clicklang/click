//! Each method names an instance of the library contract at the
//! compiler's element type. The contract supplies its ownership and
//! sequence effects.
//! Index and IndexMut return ordinary Rust references. Keep every MIR
//! reborrow, dereference and call through the returned reference.
use super::*;

impl Adapter<'_> {
    /// Resolve an inherent method or the compiler-selected Index impl.
    /// Both the declared receiver and the instantiated operands must
    /// agree with the indexed type in the source name table.
    pub(super) fn indexed_method_call(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        let [
            ..,
            a::PathElem::Impl(implementation),
            a::PathElem::Ident(method, d),
        ] = callee.item_meta.name.name.as_slice()
        else {
            return Ok(None);
        };
        if callee.item_meta.is_local || *d != a::Disambiguator::ZERO {
            return Ok(None);
        }
        let method = method.as_str();
        let indexing = matches!(method, "index" | "index_mut");
        let receiver = match (implementation, &callee.src) {
            (a::ImplElem::Ty(receiver), a::FunSource::Normal) if !indexing => &receiver.skip_binder,
            (_, a::FunSource::TraitImpl { trait_ref, .. }) if indexing => {
                let index = &self.krate.trait_decls[trait_ref.id];
                let name = if method == "index" {
                    "Index"
                } else {
                    "IndexMut"
                };
                if index.item_meta.is_local
                    || !protocol::path(&index.item_meta.name, &["core", "ops", "index", name])
                {
                    return Ok(None);
                }
                let [receiver, _] = trait_ref.generics.types.as_raw_slice() else {
                    return Ok(None);
                };
                receiver
            }
            _ => return Ok(None),
        };
        let Some(Owner::Indexed(owner, _)) = self.owner_type(receiver) else {
            return Ok(None);
        };
        let mut function = super::super::names::qualified_name([owner.name, method]);
        let Some(names) = super::super::standard_library::formal_parameters(&function) else {
            return Ok(None);
        };
        let refused = || unsupported(&format!("`{}::{method}` signature", owner.name));
        if !protocol::safe_rust_call(callee, call)
            || names.len() != call.args.len()
            || callee.generics.types.len() != pointer.generics.types.len()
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
        let element = if indexing {
            // Rust may fix the index in the impl, or take it as a type
            // argument. Require an element index in both signatures.
            let [_, index] = callee.signature.inputs.as_slice() else {
                return Err(refused());
            };
            let ty = match pointer.generics.types.as_raw_slice() {
                [ty, _] if self.ty(index)? == Type::Usize => ty,
                [ty, arg, _]
                    if protocol::bound_type(index, 0, 1) && self.ty(arg)? == Type::Usize =>
                {
                    ty
                }
                _ => return Err(refused()),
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
                || !matches!(pointee.as_ref(), Type::Collection { constructor, element: inner } if constructor == owner.name && **inner == element)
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
        super::super::names::push_type_argument(&mut function, &element_name);
        let function = self.register_core_method(
            callee,
            function,
            destination,
            arguments,
            format!("{}::{method}", owner.name),
        );
        Ok(Some(function))
    }
}

pub(super) fn native_receiver(function: &out::Function) -> bool {
    function
        .core_method
        .as_deref()
        .is_some_and(super::super::standard_library::is_conversion)
        && function.return_type.as_slice_ref().is_some()
}

impl Adapter<'_> {
    /// Rust selects these methods through an implicit slice receiver.
    /// Only the element form of SliceIndex (usize) returns Option<&T>.
    pub(super) fn optional_slice_method(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        let [
            a::PathElem::Ident(root, r),
            a::PathElem::Ident(module, m),
            a::PathElem::Impl(a::ImplElem::Ty(implementation)),
            a::PathElem::Ident(method, d),
        ] = callee.item_meta.name.name.as_slice()
        else {
            return Ok(None);
        };
        if callee.item_meta.is_local
            || root != "core"
            || module != "slice"
            || !(r.is_zero() && m.is_zero() && d.is_zero())
            || !matches!(implementation.skip_binder.kind(), a::TyKind::Slice(t, _) if protocol::variable(t))
        {
            return Ok(None);
        }
        let Some(a::TyKind::Ref(_, _, kind)) = callee.signature.inputs.first().map(|ty| ty.kind())
        else {
            return Ok(None);
        };
        let mutable = *kind == a::RefKind::Mut;
        let handle = super::super::names::slice_handle(mutable);
        let Some(range) = super::super::standard_library::handle(handle) else {
            return Ok(None);
        };
        let owner = range.owner;
        let path = format!("{owner}::{method}");
        let Some(names) =
            super::super::standard_library::optional_element_parameters(&path, mutable)
        else {
            return Ok(None);
        };
        let refused = || unsupported("optional slice element signature");
        let arity = names.len();
        let indexed = arity == 2;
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
            if constructor == handle && **e == element)
            || receiver.as_slice_ref() == Some((&element,mutable)))
            || (indexed && (self.ty(&pointer.generics.types[1])? != Type::Usize || self.ty(call.args[1].ty())? != Type::Usize))
            || !self.option_of(&call.dest.ty, |payload| matches!(payload.kind(), a::TyKind::Ref(_, ty, kind) if (*kind == a::RefKind::Mut) == mutable && self.ty(ty).ok().as_ref() == Some(&element))) {
            return Err(refused());
        }
        let mut name = super::super::names::qualified_name([owner, method.as_str()]);
        super::super::names::push_type_argument(
            &mut name,
            &element.resource_type_name().ok_or_else(refused)?,
        );
        let v = Type::Reference {
            mutable,
            pointee: Box::new(Type::Collection {
                constructor: owner.into(),
                element: Box::new(element),
            }),
        };
        Ok(Some(self.register_core_method(
            callee,
            name,
            self.ty(&call.dest.ty)?,
            [v, Type::Usize].into_iter().take(arity),
            path,
        )))
    }
}
