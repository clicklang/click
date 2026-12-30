//! A projected value has no separately addressable MIR local. Move it
//! into a consuming glue function whose receiver is an ordinary parameter.
//! Its body is precisely the drop action used for a local of that type.

use super::*;

impl Adapter<'_> {
    fn owned_enum_method(&self, ty: &a::Ty) -> Option<a::TypeDeclId> {
        let a::TyKind::Adt(r) = ty.kind() else {
            return None;
        };
        (self.enums.contains_key(&r.id) && self.drop_types.explicit.contains(&r.id)).then_some(r.id)
    }

    /// An enum transfers its active payload and a collection its live
    /// elements. Accept either where a drop selects consuming contracts.
    /// An opaque drop still requires the ordinary type_argument check.
    pub(super) fn composable_type(&self, ty: &a::Ty) -> Result<Type, String> {
        if self.imported_enum(ty) || self.indexed_type(ty).is_some() {
            self.ty(ty)
        } else {
            self.type_argument(ty)
        }
    }

    /// Register each collection contract once and follow its live
    /// element type. A checked method consumes the entire value, including
    /// its fields. Otherwise the contracts select the active variants and
    /// live indices of its children.
    pub(super) fn collection_drop(
        &self,
        ty: &a::Ty,
        element: &Type,
    ) -> Result<Option<out::ValueDrop>, String> {
        use super::super::standard_library::owner_function;
        let Some((owner, item)) = self.indexed_type(ty) else {
            return Err(unsupported("missing collection element"));
        };
        if !self.drop_runs_crate_code(item) {
            return Ok(None);
        }
        self.register_cleanup(ty)?;
        let function = owner_function(owner.cleanup, &boxed_type_name(element));
        Ok(Some(out::ValueDrop::Consume { function }))
    }

    /// The same ownership paths apply to a generic function's dropped
    /// input and to a projected element of a collection.
    pub(super) fn register_cleanup(&self, root: &a::Ty) -> Result<(), String> {
        let mut pending = vec![root.clone()];
        let mut seen = BTreeSet::new();
        while let Some(ty) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if !seen.insert(ty.clone()) || !self.drop_runs_crate_code(&ty) {
                continue;
            }
            if self.consuming_glue(&ty)?.is_some() {
                continue;
            }
            if let Some((child, inner)) = self.indexed_type(&ty) {
                let element = self.composable_type(inner)?;
                let function = super::super::standard_library::owner_function(
                    child.cleanup,
                    &boxed_type_name(&element),
                );
                if !self.core_methods.borrow().contains_key(&function) {
                    self.owner_library_function(child.cleanup, &element);
                    pending.push(inner.clone());
                }
                continue;
            }
            if !self.imported_enum(&ty) {
                return Err(unsupported(&format!(
                    "consuming cleanup through `{}` requires an enum or collection",
                    self.describe_type(&ty)
                )));
            }
            let (_, variants) = self.enum_variants(&ty)?;
            pending.extend(variants.into_iter().flat_map(|variant| variant.fields));
        }
        Ok(())
    }

    /// Define one body at the method's own binders. A differently named
    /// parameter or a concrete element uses a specialization of that proof.
    pub(super) fn consuming_glue(&self, ty: &a::Ty) -> Result<Option<String>, String> {
        let Some(id) = self.owned_enum_method(ty) else {
            return Ok(None);
        };
        let Type::Enum { name } = self.ty(ty)? else {
            return Err(unsupported("non-enum payload cleanup"));
        };
        let key = RustDestructor::Glue(name.clone()).contract_name();
        if self.value_glue.borrow().contains_key(&key) {
            return Ok(Some(key));
        }
        let method = *self
            .destructors
            .get(&id)
            .ok_or_else(|| unsupported("enum Drop method not imported"))?;
        let f = &self.krate.fun_decls[method];
        let Some(a::TyKind::Ref(_, receiver, a::RefKind::Mut)) =
            f.signature.inputs.first().map(|t| t.kind())
        else {
            return Err(unsupported("enum Drop receiver"));
        };
        let location = span(f.item_meta.span);
        let parameter = |name| out::Place {
            name: "self".into(),
            value_type: Type::Enum { name },
            span: location.clone(),
        };
        let generic =
            self.with_callable_parameters(self.callable_type_parameters(&f.generics)?, || {
                let Type::Enum { name } = self.ty(receiver)? else {
                    return Err(unsupported("generic enum Drop receiver"));
                };
                let base = RustDestructor::Glue(name.clone()).contract_name();
                if !self.value_glue.borrow().contains_key(&base) {
                    let previous = self
                        .copy_parameters
                        .replace(self.copy_type_parameters(&f.generics));
                    let action = self.value_drop(receiver);
                    let copy_parameters = self.copy_parameters.replace(previous);
                    let mut glue = external_declaration(
                        base.clone(),
                        Type::Unit,
                        vec![parameter(name)],
                        location.clone(),
                    );
                    glue.external = false;
                    glue.copy_parameters = copy_parameters;
                    glue.mir = Some(glue_body(action?));
                    self.value_glue.borrow_mut().insert(base.clone(), glue);
                }
                Ok::<_, String>(base)
            })?;
        if key != generic {
            let mut instance =
                external_declaration(key.clone(), Type::Unit, vec![parameter(name)], location);
            instance.instance_of = Some(generic);
            self.value_glue.borrow_mut().insert(key.clone(), instance);
        }
        Ok(Some(key))
    }
}

fn glue_body(action: out::ValueDrop) -> out::MirBody {
    let block = |terminator| out::MirBlock {
        statements: vec![],
        terminator,
        terminator_site: None,
    };
    out::MirBody {
        locals: vec![],
        blocks: vec![
            block(T::DropValue {
                local: "self".into(),
                action,
                target: 1,
            }),
            block(T::Return),
        ],
        object_bindings: vec![],
        return_place: out::return_place_id(),
        spellings: BTreeMap::new(),
        unnamed_locals: BTreeSet::new(),
        compound_literals: BTreeMap::new(),
        borrowed_scalars: BTreeMap::new(),
    }
}
