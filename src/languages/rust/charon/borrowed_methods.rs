//! Resolve compiler-selected calls over borrowed library handles. All
//! permissions, cursor state and sequence effects come from the interface.
use super::*;

impl Adapter<'_> {
    pub(super) fn borrowed_iterator<'t>(&self, ty: &'t a::Ty) -> Option<(&str, &'t a::Ty)> {
        let (decl, element) = self.opaque_argument(ty, 1)?;
        let a::PathElem::Ident(name, _) = decl.item_meta.name.name.last()? else {
            return None;
        };
        let handle = super::super::standard_library::handle(name)?;
        (!handle.range && protocol::path(&decl.item_meta.name, &["core", "slice", "iter", name]))
            .then_some((name, element))
    }

    pub(super) fn borrowed_type(&self, constructor: &str, element: Type) -> Result<Type, String> {
        // Supported integer iterators use the dedicated slice protocol.
        if element.is_integer() {
            return Err(unsupported(&format!(
                "type {constructor} over an integer slice"
            )));
        }
        if !matches!(
            element,
            Type::Parameter { .. } | Type::Enum { .. } | Type::Box { .. } | Type::Collection { .. }
        ) {
            return Err(unsupported(
                "slice elements other than integers or direct generic values",
            ));
        }
        Ok(Type::Borrowed {
            constructor: constructor.into(),
            element: Box::new(element),
        })
    }

    pub(super) fn borrowed_method_call(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        let [arg] = call.args.as_slice() else {
            return Ok(None);
        };
        let Some(a::PathElem::Ident(method, d)) = callee.item_meta.name.name.last() else {
            return Ok(None);
        };
        if callee.item_meta.is_local
            || *d != a::Disambiguator::ZERO
            || !matches!(
                method.as_str(),
                "deref" | "deref_mut" | "iter" | "iter_mut" | "into_iter" | "next"
            )
        {
            return Ok(None);
        }
        let Some(element) = pointer.generics.types.iter().next() else {
            return Ok(None);
        };
        let element = if method == "into_iter" {
            let Some((_, inner)) = self.borrowed_iterator(element) else {
                return Ok(None);
            };
            self.type_argument(inner)?
        } else {
            self.type_argument(element)?
        };
        if element.is_integer() && !matches!(method.as_str(), "deref" | "deref_mut") {
            return Ok(None);
        }
        let input = self.ty(arg.ty())?;
        let output = self.ty(&call.dest.ty)?;
        let refused = || unsupported("borrowed library method signature");
        if !protocol::safe_rust_call(callee, call)
            || !pointer.generics.const_generics.is_empty()
            || callee.generics.types.len() != pointer.generics.types.len()
        {
            return Err(refused());
        }
        let trait_is = |path: &[&str]| {
            let a::FunSource::TraitImpl {
                trait_ref,
                impl_ref,
                item_id,
                ..
            } = &callee.src
            else {
                return false;
            };
            let Some(tr) = self.krate.trait_decls.get(trait_ref.id) else {
                return false;
            };
            let Some(imp) = self.krate.trait_impls.get(impl_ref.id) else {
                return false;
            };
            protocol::path(&tr.item_meta.name, path)
                && protocol::iterator_method(tr, trait_ref.id, imp, *item_id, method, callee)
                && callee.item_meta.name.name[..callee.item_meta.name.name.len() - 1]
                    == imp.item_meta.name.name
        };
        let handle = |ty: &Type| {
            let Type::Borrowed {
                constructor,
                element: item,
            } = ty
            else {
                return None;
            };
            if **item != element {
                return None;
            }
            super::super::standard_library::handle(constructor)
        };
        let owner = match (method.as_str(), &input) {
            ("deref" | "deref_mut", Type::Reference { mutable, pointee }) => {
                let Type::Collection {
                    constructor,
                    element: item,
                } = pointee.as_ref()
                else {
                    return Ok(None);
                };
                let range = handle(&output).is_some_and(|h| {
                    h.range && h.owner == constructor.as_str() && h.mutable == *mutable
                });
                if **item != element
                    || pointer.generics.types.len() != 2
                    || *mutable != (method == "deref_mut")
                    || !trait_is(&[
                        "core",
                        "ops",
                        "deref",
                        if *mutable { "DerefMut" } else { "Deref" },
                    ])
                    || !(range || output.as_slice_ref() == Some((&element, *mutable)))
                {
                    return Err(refused());
                }
                constructor.as_str()
            }
            ("into_iter", Type::Borrowed { constructor, .. }) => {
                if pointer.generics.types.len() != 1
                    || !matches!(arg, a::Operand::Move(_))
                    || !trait_is(&["core", "iter", "traits", "collect", "IntoIterator"])
                    || !matches!(callee.signature.inputs.as_slice(), [ty] if protocol::variable(ty))
                    || !protocol::variable(&callee.signature.output)
                    || self.ty(&pointer.generics.types[0])? != input
                    || input != output
                    || !handle(&input).is_some_and(|h| !h.range)
                {
                    return Err(refused());
                }
                constructor.as_str()
            }
            ("iter" | "iter_mut", Type::Borrowed { .. }) => {
                let mutable = method == "iter_mut";
                let (Some(range), Some(cursor)) = (handle(&input), handle(&output)) else {
                    return Err(refused());
                };
                if pointer.generics.types.len() != 1
                    || !matches!(callee.src, a::FunSource::Normal)
                    || !matches!(callee.item_meta.name.name.as_slice(), [
                        a::PathElem::Ident(root, _), a::PathElem::Ident(module, _),
                        a::PathElem::Impl(a::ImplElem::Ty(_)), _
                    ] if root == "core" && module == "slice")
                    || !range.range
                    || cursor.range
                    || range.owner != cursor.owner
                    || range.mutable != mutable
                    || cursor.mutable != mutable
                {
                    return Err(refused());
                }
                "slice"
            }
            (
                "next",
                Type::Reference {
                    mutable: true,
                    pointee,
                },
            ) => {
                let Type::Borrowed { constructor, .. } = pointee.as_ref() else {
                    return Ok(None);
                };
                let cursor = handle(pointee).filter(|h| !h.range).ok_or_else(refused)?;
                if pointer.generics.types.len() != 1
                    || !trait_is(&["core", "iter", "traits", "iterator", "Iterator"])
                    || !self.option_of(&call.dest.ty, |payload| {
                        matches!(payload.kind(), a::TyKind::Ref(_, ty, kind)
                            if (*kind == a::RefKind::Mut) == cursor.mutable
                                && self.ty(ty).ok().as_ref() == Some(&element))
                    })
                {
                    return Err(refused());
                }
                constructor.as_str()
            }
            _ => return Ok(None),
        };
        if owner == "slice" || method == "next" {
            let (inputs, result) = self.signature_types_at(callee, &[Some(element.clone())])?;
            if inputs != [input.clone()] || result != output {
                return Err(refused());
            }
        }
        let mut name = super::super::names::qualified_name([owner, method.as_str()]);
        if !super::super::standard_library::is_library_generic(&name) {
            return Ok(None);
        }
        super::super::names::push_type_argument(
            &mut name,
            &element.resource_type_name().ok_or_else(refused)?,
        );
        let method = format!("{owner}::{method}");
        Ok(Some(self.register_core_method(
            callee,
            name,
            output,
            [input],
            method,
        )))
    }
}
