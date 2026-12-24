//! Each method names an instance of the library contract at the
//! compiler's element type. The contract supplies its ownership and
//! sequence effects.
//!
//! The compiler reads `v[i]` through a reference, `r = <Vec<T> as
//! Index<usize>>::index(&v, i); x = copy *r`. A vector's elements are
//! values of the model, not memory, so the importer reads the element
//! itself: `r` holds the element, and each `*r` reads `r`
//! (`vec_index_body`).
use super::*;

/// Bind the source method to its library parameter names. The ordinary
/// contract signature check compares the instantiated input and result types.
const METHODS: &[(&str, &[&str])] = &[
    ("new", &[]),
    ("with_capacity", &["capacity"]),
    ("push", &["v", "x"]),
    ("pop", &["v"]),
    ("len", &["v"]),
    ("index", &["v", "i"]),
];

impl Adapter<'_> {
    /// The `Vec` method a call of `callee` is, when it is one the library
    /// specifies: an inherent method of `alloc::vec::Vec`, or `index` of its
    /// `core::ops::Index` implementation.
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
            (a::ImplElem::Ty(receiver), a::FunSource::Normal) => (method != "index"
                && self.vec_element(&receiver.skip_binder).is_some())
            .then_some((method, parameters)),
            (_, a::FunSource::TraitImpl { trait_ref, .. }) if method == "index" => {
                let index = &self.krate.trait_decls[trait_ref.id];
                (!index.item_meta.is_local
                    && protocol::path(&index.item_meta.name, &["core", "ops", "index", "Index"]))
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
        let element = if method == "index" {
            // The index adapter changes one shared reference into a
            // copied scalar. It cannot manufacture a by-value owner.
            let [
                Type::Reference {
                    mutable: false,
                    pointee,
                },
                Type::Usize,
            ] = arguments.as_slice()
            else {
                return Err(refused());
            };
            let Type::Vec { element } = pointee.as_ref() else {
                return Err(refused());
            };
            if !element.is_scalar() || destination != **element {
                return Err(unsupported("a vector index that does not copy a scalar"));
            }
            destination.clone()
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

    /// `body` with the result of each `v[i]` read as the element itself, or
    /// `None` when it indexes no vector.
    ///
    /// The call's destination, a `&T`, becomes a `T`, and each `*r` reads
    /// `r`. Only a destination the body reads through and nothing else is
    /// rewritten: the compiler's `x = copy *r`, or `*r` as an operand.
    /// Anything else, a reference kept or passed on, is refused.
    pub(super) fn vec_index_body(&self, body: &u::ExprBody) -> Result<Option<u::ExprBody>, String> {
        let mut results = Vec::new();
        for block in &body.body {
            let u::TerminatorKind::Call { call, .. } = &block.terminator.kind else {
                continue;
            };
            let Some(callee) = self.regular_callee(call) else {
                continue;
            };
            if !matches!(self.vec_method(callee), Some(("index", _))) {
                continue;
            }
            let (Some(result), a::TyKind::Ref(_, element, a::RefKind::Shared)) =
                (call.dest.as_local(), call.dest.ty.kind())
            else {
                return Err(unsupported("`Vec` index result"));
            };
            results.push((result, element.clone()));
        }
        if results.is_empty() {
            return Ok(None);
        }
        let mut body = body.clone();
        for (result, element) in results {
            // Every mention of the result other than the call's destination
            // and its storage markers is a read through it.
            let mut mentions = 0;
            let mut reads = 0;
            for block in &body.body {
                block.dyn_visit(|local: &a::LocalId| {
                    if *local == result {
                        mentions += 1;
                    }
                });
                block.dyn_visit(|place: &a::Place| {
                    if matches!(&place.kind, a::PlaceKind::Projection(base, a::ProjectionElem::Deref)
                        if base.as_local() == Some(result))
                    {
                        reads += 1;
                    }
                });
                for statement in &block.statements {
                    if matches!(statement.kind,
                        u::StatementKind::StorageLive(local) | u::StatementKind::StorageDead(local)
                            if local == result)
                    {
                        reads += 1;
                    }
                }
            }
            if mentions != reads + 1 {
                return Err(unsupported(
                    "`Vec` index result used other than to read the element",
                ));
            }
            body.locals.locals[result].ty = element.clone();
            for block in body.body.iter_mut() {
                block.dyn_visit_mut(|place: &mut a::Place| {
                    let through = matches!(&place.kind,
                        a::PlaceKind::Projection(base, a::ProjectionElem::Deref)
                            if base.as_local() == Some(result));
                    if through || place.as_local() == Some(result) {
                        *place = a::Place::new(result, element.clone());
                    }
                });
            }
        }
        Ok(Some(body))
    }
}
