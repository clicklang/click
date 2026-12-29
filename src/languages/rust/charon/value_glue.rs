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

    /// A container can move such a value when it also has a rule to
    /// discharge the element cleanup. Arbitrary generic calls retain
    /// the stricter abstract-drop rule.
    pub(super) fn collection_element(&self, ty: &a::Ty) -> Result<Type, String> {
        if self.owned_enum_method(ty).is_some() {
            self.ty(ty)
        } else {
            self.type_argument(ty)
        }
    }

    pub(super) fn collection_drop(
        &self,
        ty: &a::Ty,
        element: &Type,
    ) -> Result<Option<out::ValueDrop>, String> {
        let Some(item) = self.vec_element(ty) else {
            return Err(unsupported("missing collection element"));
        };
        if self.consuming_glue(item)?.is_none() {
            return Ok(None);
        }
        let function =
            self.owner_library_function(super::super::standard_library::VEC_DROP, element);
        Ok(Some(out::ValueDrop::Consume { function }))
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
