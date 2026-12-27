//! Validate Rust slice splits by identity and signature. Integer slices
//! use the wide slice contracts. Generic vector splits return a pair of
//! opaque handles whose loans are specified in borrowed.interface.click.
use super::protocol::variable;
use super::*;

/// Whether `ty` is a slice of the declaration's type parameter borrowed
/// as `kind`, `&[T]` or `&mut [T]`.
fn generic_slice(ty: &a::Ty, kind: a::RefKind) -> bool {
    matches!(ty.kind(), a::TyKind::Ref(_, pointee, k) if *k == kind
        && matches!(pointee.kind(), a::TyKind::Slice(element, _) if variable(element)))
}

impl Adapter<'_> {
    /// Whether `ty` is the builtin pair whose components both satisfy
    /// `component`.
    pub(super) fn builtin_pair(&self, ty: &a::Ty, component: impl Fn(&a::Ty) -> bool) -> bool {
        let a::TyKind::Adt(r) = ty.kind() else {
            return false;
        };
        let Some(decl) = self.krate.type_decls.get(r.id) else {
            return false;
        };
        r.builtin == Some(a::BuiltinAdt::Tuple)
            && matches!(decl.src, a::TypeSource::Builtin(a::BuiltinAdt::Tuple))
            && !decl.item_meta.is_local
            && matches!(decl.item_meta.name.name.as_slice(), [a::PathElem::Builtin(a::BuiltinPathElem::Tuple(2), d)] if d.is_zero())
            && decl.generics.types.len() == 2
            && decl.generics.regions.is_empty()
            && decl.generics.const_generics.is_empty()
            && matches!(&decl.kind, a::TypeDeclKind::Struct(fields) if fields.len() == 2
                && fields.iter().enumerate().all(|(index, field)|
                    matches!(field.ty.kind(), a::TyKind::TypeVar(a::DeBruijnVar::Bound(depth, id)) if depth.index == 0 && id.index() == index)))
            && r.generics.regions.is_empty()
            && r.generics.const_generics.is_empty()
            && r.generics.types.len() == 2
            && r.generics.types.iter().all(component)
    }

    /// Resolve the split at the element type chosen by the compiler.
    pub(super) fn slice_split_at_call(
        &self,
        callee: &a::FunDecl,
        pointer: &a::FnPtr,
        call: &a::Call,
    ) -> Result<Option<String>, String> {
        let mutable = match callee.item_meta.name.name.last() {
            _ if callee.item_meta.is_local => return Ok(None),
            Some(a::PathElem::Ident(name, _)) if name == "split_at" => false,
            Some(a::PathElem::Ident(name, _)) if name == "split_at_mut" => true,
            _ => return Ok(None),
        };
        let (method_name, kind, core_method) = if mutable {
            (
                "split_at_mut",
                a::RefKind::Mut,
                super::super::standard_library::SLICE_SPLIT_AT_MUT,
            )
        } else {
            (
                "split_at",
                a::RefKind::Shared,
                super::super::standard_library::SLICE_SPLIT_AT,
            )
        };
        let refused = || unsupported(&format!("{method_name} declaration/type mismatch"));
        let declared = matches!(callee.item_meta.name.name.as_slice(), [
                a::PathElem::Ident(core, c),
                a::PathElem::Ident(slice, s),
                a::PathElem::Impl(a::ImplElem::Ty(receiver)),
                a::PathElem::Ident(method, m),
            ] if core == "core" && slice == "slice" && method == method_name
                && c.is_zero() && s.is_zero() && m.is_zero()
                && matches!(receiver.skip_binder.kind(), a::TyKind::Slice(element, _) if variable(element)));
        if !declared
            || !matches!(callee.src, a::FunSource::Normal)
            || callee.signature.is_unsafe
            || callee.signature.is_variadic
            || callee.signature.abi != a::Abi::Rust
            || call.safety == a::CallSafety::Unsafe
            || callee.generics.regions.len() != 1
            || callee.generics.types.len() != 1
            || !callee.generics.const_generics.is_empty()
            || pointer.generics.regions.len() != 1
            || pointer.generics.types.len() != 1
            || !pointer.generics.const_generics.is_empty()
            || !matches!(callee.signature.inputs.as_slice(), [slice, size]
                if generic_slice(slice, kind) && self.ty(size).ok() == Some(Type::Usize))
            || !self.builtin_pair(&callee.signature.output, |component| {
                component == &callee.signature.inputs[0]
            })
        {
            return Err(refused());
        }
        // The same element type and mutability flow to both halves.
        let element = self.ty(&pointer.generics.types[0])?;
        let slice = if element.is_integer() {
            Type::slice_ref(element.clone(), mutable)
        } else {
            self.borrowed_type(
                if mutable { "SliceMut" } else { "SliceRef" },
                element.clone(),
            )
            .map_err(|_| unsupported(&format!("{method_name} of a slice of other than integers")))?
        };
        let [receiver, midpoint] = call.args.as_slice() else {
            return Err(unsupported(&format!("{method_name} arity")));
        };
        if self.ty(receiver.ty())? != slice || self.ty(midpoint.ty())? != Type::Usize {
            return Err(unsupported(&format!("{method_name} argument types")));
        }
        let pair = Type::Tuple {
            components: vec![slice.clone(), slice.clone()],
        };
        if !self.builtin_pair(&call.dest.ty, |component| {
            self.ty(component).ok().as_ref() == Some(&slice)
        }) || self.ty(&call.dest.ty)? != pair
        {
            return Err(unsupported(&format!("{method_name} destination type")));
        }
        if matches!(slice, Type::Borrowed { .. }) {
            // vector_receivers validates and recovers the Vec dereference.
            let mut name = super::super::names::qualified_name(["Vec", method_name]);
            super::super::names::push_type_argument(
                &mut name,
                &element.resource_type_name().ok_or_else(refused)?,
            );
            let vector = Type::Reference {
                mutable,
                pointee: Box::new(Type::Vec {
                    element: Box::new(element),
                }),
            };
            return Ok(Some(self.register_core_method(
                callee,
                name,
                pair,
                [("v", vector), ("mid", Type::Usize)],
                format!("Vec::{method_name}"),
            )));
        }
        let type_name = element.scalar_name().expect("an integer");
        let mut function = super::super::names::qualified_name(["slice", method_name]);
        super::super::names::push_type_argument(&mut function, type_name);
        let function = self.register_core_method(
            callee,
            function,
            pair,
            [("s", slice), ("mid", Type::Usize)],
            core_method.into(),
        );
        Ok(Some(function))
    }

    /// A deref temporary denotes the vector receiver, checked separately
    /// by vector_receivers. Other splits must borrow an existing slice loan.
    /// Keep the two signatures distinct even at the same element type.
    pub(super) fn nested_splits(&self, blocks: &mut [out::MirBlock]) -> Result<(), String> {
        let mut methods = self.core_methods.borrow_mut();
        let mut conversions = BTreeSet::new();
        let mut splits = Vec::new();
        for (id, block) in blocks.iter().enumerate() {
            crate::instrumentation::record_deterministic_work(1);
            let T::Call {
                function: MirCallee::Direct(name),
                destination: Some(dest),
                ..
            } = &block.terminator
            else {
                continue;
            };
            match methods
                .get(name)
                .and_then(|method| method.core_method.as_deref())
            {
                Some("Vec::deref" | "Vec::deref_mut") => {
                    conversions.insert(dest.clone());
                }
                Some("Vec::split_at" | "Vec::split_at_mut") => splits.push(id),
                _ => {}
            }
        }
        for id in splits {
            let T::Call {
                function: MirCallee::Direct(name),
                arguments,
                ..
            } = &mut blocks[id].terminator
            else {
                unreachable!()
            };
            if matches!(arguments.first(), Some(E::Local { name }) if conversions.contains(name)) {
                continue;
            }
            let original = &methods[name];
            let half = original
                .return_type
                .split_half()
                .ok_or_else(|| unsupported("nested split result"))?;
            let (element, mutable) = half.slice_handle().unwrap();
            let (owner, method) = if mutable {
                ("SliceMut", "split_at_mut")
            } else {
                ("SliceRef", "split_at")
            };
            let mut nested = super::super::names::qualified_name([owner, method]);
            super::super::names::push_type_argument(
                &mut nested,
                &element
                    .resource_type_name()
                    .ok_or_else(|| unsupported("slice element resource"))?,
            );
            let mut parameters = vec![("s", half.clone()), ("mid", Type::Usize)];
            if mutable {
                parameters.push(("v", original.parameters[0].value_type.clone()));
            }
            let declaration = core_declaration(
                &nested,
                original.return_type.clone(),
                parameters,
                format!("{owner}::{method}"),
                original.span.clone(),
            );
            methods.entry(nested.clone()).or_insert(declaration);
            *name = nested;
        }
        Ok(())
    }

    /// A MIR borrow of an indexed handle is a loan with an expiry. Give it
    /// the same call boundary as compiler-selected Index and IndexMut calls.
    pub(super) fn slice_index_calls(
        &self,
        blocks: &mut Vec<out::MirBlock>,
        locals: &[out::Place],
    ) -> Result<(), String> {
        let handles: BTreeMap<_, _> = locals
            .iter()
            .filter(|p| {
                matches!(&p.value_type, Type::Borrowed { constructor, .. }
                if matches!(constructor.as_str(), "SliceMut" | "SliceRef"))
            })
            .map(|p| (&p.name, p))
            .collect();
        if handles.is_empty() {
            return Ok(());
        }
        for start in 0..blocks.len() {
            let mut current = start;
            let mut site = None;
            for statement in std::mem::take(&mut blocks[start].statements) {
                crate::instrumentation::record_deterministic_work(1);
                if let S::Site { site: id } = &statement {
                    site = Some(*id);
                }
                if let S::Assign {
                    target: E::Local { name: dest },
                    value: E::Borrow { place, value_type },
                } = &statement
                    && let E::Index { slice, index } = place.as_ref()
                    && let E::Local { name } = slice.as_ref()
                    && let Some(handle) = handles.get(name)
                    && let Type::Borrowed {
                        constructor,
                        element,
                    } = &handle.value_type
                {
                    let mutable = constructor == "SliceMut";
                    let method = if mutable { "index_mut" } else { "index" };
                    let mut function =
                        super::super::names::qualified_name([constructor.as_str(), method]);
                    super::super::names::push_type_argument(
                        &mut function,
                        &element
                            .resource_type_name()
                            .ok_or_else(|| unsupported("slice element resource"))?,
                    );
                    let mut params = vec![("s", handle.value_type.clone()), ("i", Type::Usize)];
                    if mutable {
                        params.push((
                            "v",
                            Type::Reference {
                                mutable,
                                pointee: Box::new(Type::Vec {
                                    element: element.clone(),
                                }),
                            },
                        ));
                    }
                    self.core_methods
                        .borrow_mut()
                        .entry(function.clone())
                        .or_insert_with(|| {
                            core_declaration(
                                &function,
                                value_type.clone(),
                                params,
                                format!("{constructor}::{method}"),
                                handle.span.clone(),
                            )
                        });
                    let target = blocks.len();
                    let call = T::Call {
                        function: MirCallee::Direct(function),
                        arguments: vec![(**slice).clone(), (**index).clone()],
                        owned_arguments: vec![],
                        destination: Some(dest.clone()),
                        target,
                        result: None,
                    };
                    let block = &mut blocks[current];
                    let terminator = std::mem::replace(&mut block.terminator, call);
                    let terminator_site = std::mem::replace(&mut block.terminator_site, site);
                    blocks.push(out::MirBlock {
                        statements: Vec::new(),
                        terminator,
                        terminator_site,
                    });
                    current = target;
                } else {
                    blocks[current].statements.push(statement);
                }
            }
        }
        Ok(())
    }
}
