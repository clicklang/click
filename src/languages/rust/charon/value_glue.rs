//! A projected value has no separately addressable MIR local. Move it
//! into a consuming glue function whose receiver is an ordinary parameter.
//! Its body is precisely the drop action used for a local of that type.

use super::*;

impl Adapter<'_> {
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

    /// Declare the operation with its receiver type, even if the only use
    /// of that type is a contract or a field. A declaration alone never
    /// obliges the caller to satisfy any of its preconditions.
    pub(super) fn declare_collection_drop(&self, method: &str, element: &Type) {
        let name =
            super::super::standard_library::owner_function(method, &boxed_type_name(element));
        if !self.core_methods.borrow().contains_key(&name) {
            self.owner_library_function(method, element);
            self.contract_methods.borrow_mut().insert(name);
        }
    }

    /// A drop in the program selects the operation unconditionally.
    pub(super) fn collection_drop(
        &self,
        ty: &a::Ty,
        element: &Type,
    ) -> Result<out::ValueDrop, String> {
        use super::super::standard_library::owner_function;
        let Some((owner, _)) = self.indexed_type(ty) else {
            return Err(unsupported("missing collection element"));
        };
        let function = owner_function(owner.cleanup, &boxed_type_name(element));
        self.contract_methods.borrow_mut().remove(&function);
        Ok(out::ValueDrop::Consume { function })
    }

    /// Bind each receiver only after all Drop methods have names. Register
    /// specializations at declaration time, whether selected by a program
    /// operation or by a contract on an otherwise opaque argument.
    pub(super) fn enum_drop_methods(&self) -> Result<Vec<out::Function>, String> {
        let mut functions = BTreeMap::new();
        loop {
            let pending = std::mem::take(&mut self.enum_instances.borrow_mut().consuming);
            if pending.is_empty() {
                break;
            }
            for (id, name) in pending {
                crate::instrumentation::record_deterministic_work(1);
                if let Some(&method) = self.destructors.get(&id) {
                    self.declare_enum_drop(method, name, &mut functions)?;
                }
            }
        }
        Ok(functions.into_values().collect())
    }

    /// Define one body at the method's own binders. A differently named
    /// parameter or a concrete element uses a specialization of that proof.
    fn declare_enum_drop(
        &self,
        method: a::FunDeclId,
        name: String,
        functions: &mut BTreeMap<String, out::Function>,
    ) -> Result<(), String> {
        let key = RustDestructor::Glue(name.clone()).contract_name();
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
                if !functions.contains_key(&base) {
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
                    functions.insert(base.clone(), glue);
                }
                Ok::<_, String>(base)
            })?;
        if key != generic {
            let mut instance =
                external_declaration(key.clone(), Type::Unit, vec![parameter(name)], location);
            instance.instance_of = Some(generic);
            functions.insert(key.clone(), instance);
        }
        Ok(())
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
