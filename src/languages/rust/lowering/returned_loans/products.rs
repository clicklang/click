//! Group components by the opening that owns them. A child can return
//! a reborrow while a sibling returns the handle itself. The original
//! product, in its own field order, remains the input to its expiry.
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use crate::languages::rust::{
    LoanBacking, LoanComponent, LoanProduct, Reborrow, loans::specialize_operation,
};

type Path<'a> = (Forwarding, &'a str);

/// Retain output order across roots. Each path is processed exactly once.
pub(super) fn by_opening(calls: Vec<Path<'_>>) -> Vec<Vec<Path<'_>>> {
    let mut roots = BTreeMap::new();
    let mut groups = Vec::<Vec<_>>::new();
    for (call, name) in calls {
        work(1);
        let index = *roots.entry(call.block).or_insert_with(|| {
            groups.push(Vec::new());
            groups.len() - 1
        });
        groups[index].push((call, name));
    }
    groups
}

/// Follow only a declared element loan on a range handle. Its hidden
/// backing, if any, is checked against the parent during composition.
pub(super) fn receiver(method: &Function) -> Option<&Type> {
    let ty = &method.parameters.first()?.value_type;
    let (element, mutable) = ty.slice_handle()?;
    let Type::Reference {
        mutable: access,
        pointee,
    } = &method.return_type
    else {
        return None;
    };
    if *access != mutable || element != pointee.as_ref() {
        return None;
    }
    let loan = standard_library::returned_loan(method)?;
    (loan.expiry.uses_result()
        && matches!(
            (mutable, &loan.backing),
            (true, LoanBacking::Inherited(_)) | (false, LoanBacking::Shared)
        )
        && method
            .parameters
            .get(1..1 + loan.arguments.len())?
            .iter()
            .all(|p| p.value_type == Type::Usize))
    .then_some(ty)
}

pub(super) fn component(
    f: &Function,
    handle: &Type,
    fields: &[Type],
    field: usize,
    call: Option<(&Function, &[LoanInput])>,
) -> Result<LoanComponent, String> {
    let output = fields.get(field).ok_or(NO_ORIGIN)?;
    let child = if let Some((method, args)) = call {
        let loan = standard_library::returned_loan(method).ok_or(NO_ORIGIN)?;
        if receiver(method) != Some(handle)
            || &method.return_type != output
            || !(loan.expiry.arguments..=loan.arguments.len()).contains(&args.len())
            || !args
                .iter()
                .all(|arg| declarations::input_matches(f, arg, &Type::Usize))
        {
            return Err(NO_ORIGIN.into());
        }
        Some(Reborrow {
            inherited: loan.parent_type().is_some(),
            arguments: args[..loan.expiry.arguments].to_vec(),
            expiry: loan.expiry.name().into(),
            operation: loan.operation,
        })
    } else {
        if handle != output {
            return Err(NO_ORIGIN.into());
        }
        None
    };
    Ok(LoanComponent { field, child })
}

impl FunctionIndex<'_> {
    pub(super) fn product(
        &self,
        f: &Function,
        callee: &Function,
        first: &Forwarding,
        others: Vec<Path<'_>>,
        children: &mut Vec<usize>,
    ) -> Result<LoanProduct, String> {
        let handles = &callee.return_type;
        let Type::Tuple { components } = handles else {
            return Err(NO_ORIGIN.into());
        };
        let Type::Tuple { components: fields } = &f.return_type else {
            return Err(NO_ORIGIN.into());
        };
        let mut slots = vec![None; components.len()];
        for path in std::iter::once(first).chain(others.iter().map(|(path, _)| path)) {
            work(1);
            if !path.nested.is_empty() || path.guard.is_some() || path.inputs != first.inputs {
                return Err(NO_ORIGIN.into());
            }
            let index = path.projection.ok_or(NO_ORIGIN)?;
            let field = path.field.ok_or(NO_ORIGIN)?;
            let slot = slots.get_mut(index).ok_or(NO_ORIGIN)?;
            if slot.is_some() {
                return Err(NO_ORIGIN.into());
            }
            let call = if let Some((block, args)) = &path.child {
                let T::Call {
                    function: MirCallee::Direct(target),
                    ..
                } = &f.mir.as_ref().ok_or(NO_ORIGIN)?.blocks[*block].terminator
                else {
                    return Err(NO_ORIGIN.into());
                };
                let method = self.functions.get(target.as_str()).ok_or(NO_ORIGIN)?;
                children.push(*block);
                Some((*method, args.as_slice()))
            } else {
                None
            };
            *slot = Some(component(f, &components[index], fields, field, call)?);
        }
        Ok(LoanProduct {
            arity: fields.len(),
            handles: handles.clone(),
            components: slots.into_iter().collect::<Option<_>>().ok_or(NO_ORIGIN)?,
            snapshot: None,
        })
    }

    /// A generic caller can be the only place the instantiated handles
    /// and child companions occur. No body or call-site block travels
    /// with the composed loan.
    pub(super) fn specialize_product(
        &mut self,
        f: &Function,
        source: &mut Origin<'_>,
    ) -> Result<(), String> {
        let loan = &mut source.loan;
        let LoanProjection::Product(group) = &mut loan.projection else {
            return Err(NO_ORIGIN.into());
        };
        // The whole tuple was classified once. This group owns only
        // its particular fields, even if many splits share the tuple.
        let Type::Tuple { components: fields } = &f.return_type else {
            return Err(NO_ORIGIN.into());
        };
        let owner = &f.parameters[loan.receiver].value_type;
        let Type::Reference { pointee, .. } = owner else {
            return Err(NO_ORIGIN.into());
        };
        let Type::Collection { element, .. } = pointee.as_ref() else {
            return Err(NO_ORIGIN.into());
        };
        let name = element.resource_type_name().ok_or(NO_ORIGIN)?;
        let mutable = matches!(loan.backing, LoanBacking::Mutable);
        let Type::Tuple { components } = &mut group.handles else {
            return Err(NO_ORIGIN.into());
        };
        if fields.len() != group.arity || components.len() != group.components.len() {
            return Err(NO_ORIGIN.into());
        }
        for (slot, part) in components.iter_mut().zip(&mut group.components) {
            work(1);
            let Type::Borrowed { element: ty, .. } = slot else {
                return Err(NO_ORIGIN.into());
            };
            ty.clone_from(element);
            let output = fields.get(part.field).ok_or(NO_ORIGIN)?;
            let Some(child) = &mut part.child else {
                if slot != output {
                    return Err(NO_ORIGIN.into());
                }
                continue;
            };
            let Type::Reference {
                mutable: access,
                pointee,
            } = output
            else {
                return Err(NO_ORIGIN.into());
            };
            if child.inherited != mutable || *access != mutable || pointee != element {
                return Err(NO_ORIGIN.into());
            }
            child.operation = names::split_type_arguments(&child.operation).0;
            child.expiry = specialize_operation(&mut child.operation, &name);
            let args = std::iter::once(slot.clone())
                .chain(child.arguments.iter().map(|_| Type::Usize))
                .chain(child.inherited.then(|| owner.clone()))
                .chain(std::iter::once(output.clone()));
            self.product_companion(f, &child.expiry, Type::Unit, args)?;
        }
        if group.components.iter().any(|part| part.child.is_some()) {
            standard_library::nested_split(source.library).ok_or(NO_ORIGIN)?;
            // Recreating a hidden handle needs every descriptor input,
            // even those the parent never needs when closing.
            if loan.arguments.len() + 1 != source.library.parameters.len() {
                return Err(NO_ORIGIN.into());
            }
            let mut snapshot = names::split_type_arguments(&source.library.name).0;
            names::push_path_segment(&mut snapshot, "snapshot");
            names::push_type_argument(&mut snapshot, &name);
            let view = Type::Reference {
                mutable: false,
                pointee: pointee.clone(),
            };
            self.product_companion(
                f,
                &snapshot,
                group.handles.clone(),
                std::iter::once(view).chain(loan.arguments.iter().map(|_| Type::Usize)),
            )?;
            group.snapshot = Some(snapshot);
        }
        Ok(())
    }

    fn product_companion(
        &mut self,
        f: &Function,
        name: &str,
        result: Type,
        inputs: impl IntoIterator<Item = Type>,
    ) -> Result<(), String> {
        let (generic, _) = names::split_type_arguments(name);
        let method = names::rust_display_name(&generic).ok_or(NO_ORIGIN)?;
        if !standard_library::is_library_generic(&generic) {
            return Err(NO_ORIGIN.into());
        }
        if let Some(existing) = self.functions.get(name) {
            if standard_library::library_generic(existing).as_ref() != Some(&generic) {
                return Err("colliding Rust loan companion".into());
            }
        } else {
            self.companions.entry(name.to_owned()).or_insert_with(|| {
                charon::generic_declaration(name, result, inputs, method, f.span.clone())
            });
        }
        Ok(())
    }
}
