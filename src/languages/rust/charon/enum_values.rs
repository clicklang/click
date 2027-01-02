//! A variant is interpreted in the parameter scope of its declaration,
//! at its formal arguments for the sidecar and its actual arguments for
//! the program. Embedded records are single-constructor products.

use super::*;

/// Imported constructors are ordered by their field and argument dependencies.
/// A local declaration can mention other datatypes even at no type arguments.
#[derive(Default)]
pub(in crate::languages::rust) struct EnumInstances {
    pub(super) names: BTreeSet<String>,
    active: BTreeSet<a::TypeDeclId>,
    borrowed: BTreeSet<String>,
    pub(super) ordered: Vec<out::Enum>,
    /// A type can be imported before the function implementing its Drop.
    pub(super) consuming: Vec<(a::TypeDeclId, String)>,
    pub(super) products: BTreeMap<String, out::EnumTemplate>,
}

impl EnumInstances {
    pub(super) fn carries_loan(&self, ty: &Type) -> bool {
        matches!(ty, Type::Enum { name } if self.borrowed.contains(name))
    }

    fn push(&mut self, declaration: out::Enum) {
        // Children have already been registered. Retain temporaries that
        // loan lowering will need even when a caller only tests their tag.
        if declaration
            .variants
            .iter()
            .flat_map(|v| &v.fields)
            .any(|field| {
                matches!(field, Type::Reference { .. } if !field.is_wide_reference())
                    || self.carries_loan(field)
            })
        {
            self.borrowed.insert(declaration.name.clone());
        }
        self.ordered.push(declaration);
    }

    /// A library signature and a Rust call can independently require
    /// the same enum instance, including a companion's intermediate type.
    pub(in crate::languages::rust) fn library(
        &mut self,
        generic: &str,
        arguments: Vec<Type>,
    ) -> Option<Type> {
        use crate::languages::rust::names;
        let name = match (generic, arguments.as_slice()) {
            ("Option", [payload]) if payload.is_str_ref() => names::option_type_name("&str"),
            ("Option", [payload]) => names::option_type_name(&payload.enum_argument_name()?),
            ("Result", [ok, err]) => {
                names::result_type_name(&ok.enum_argument_name()?, &err.enum_argument_name()?)
            }
            _ => return None,
        };
        if !self.names.insert(name.clone()) {
            return Some(Type::Enum { name });
        }
        let variant = |name: &str, field: Option<&Type>| out::Variant {
            name: name.into(),
            field_names: Vec::new(),
            fields: field.into_iter().cloned().collect(),
        };
        let variants = match (generic, arguments.as_slice()) {
            ("Option", [payload]) => vec![variant("None", None), variant("Some", Some(payload))],
            ("Result", [ok, err]) => vec![variant("Ok", Some(ok)), variant("Err", Some(err))],
            _ => unreachable!("only the library enum adapters use record"),
        };
        self.push(out::Enum {
            name: name.clone(),
            has_drop: false,
            generic: Some(generic.into()),
            arguments,
            variants,
        });
        Some(Type::Enum { name })
    }
}

impl Adapter<'_> {
    /// An embedded record is one value. Keep the compiler's ordinary
    /// record for a separate local, argument or reference of the same type.
    pub(super) fn embedded_type(&self, ty: &a::Ty) -> Result<Type, String> {
        let value = self.signature_type(ty)?;
        self.register_product(ty, &value)?;
        Ok(value)
    }

    pub(super) fn register_product(&self, ty: &a::Ty, value: &Type) -> Result<(), String> {
        if let Type::Record { name } = value
            && !self.enum_instances.borrow().names.contains(name)
        {
            let id = self.struct_id(ty)?;
            let instance = self.record_instances.borrow().get(name).cloned();
            let (_, arguments, spellings) =
                instance.unwrap_or_else(|| (id, Vec::new(), Vec::new()));
            self.record_local_enum(id, name, arguments, spellings)?;
            if let Some(base) = self.generic_records.get(&id)
                && !self.enum_instances.borrow().products.contains_key(base)
            {
                let template = self.enum_template(id)?;
                self.enum_instances
                    .borrow_mut()
                    .products
                    .insert(base.clone(), template);
            }
        }
        Ok(())
    }

    pub(super) fn enum_template(&self, id: a::TypeDeclId) -> Result<out::EnumTemplate, String> {
        let parameters = self.krate.type_decls[id]
            .generics
            .types
            .iter()
            .map(|p| p.name.clone())
            .collect::<Vec<_>>();
        let formal = parameters
            .iter()
            .map(|name| Type::Parameter { name: name.clone() })
            .collect::<Vec<_>>();
        let variants = self.local_variants(id, &formal, Vec::new())?;
        Ok(out::EnumTemplate {
            parameters,
            variants,
        })
    }

    pub(super) fn product_constructor(&self, id: a::TypeDeclId) -> Result<String, String> {
        match self.krate.type_decls[id].item_meta.name.name.last() {
            Some(a::PathElem::Ident(name, _)) => Ok(name.clone()),
            _ => Err(unsupported("record constructor")),
        }
    }

    fn variant(
        &self,
        name: String,
        fields: &charon_lib::ids::IndexVec<a::FieldId, a::Field>,
    ) -> Result<out::Variant, String> {
        let mut types = Vec::new();
        for field in fields.iter() {
            crate::instrumentation::record_deterministic_work(1);
            let ty = self.embedded_type(&field.ty)?;
            if ty.enum_argument_name().is_none() || matches!(ty, Type::Borrowed { .. }) {
                return Err(unsupported("enum field without a supported value type"));
            }
            types.push(ty);
        }
        Ok(out::Variant {
            name,
            field_names: if fields.iter().any(|field| !field.is_positional) {
                fields.iter().map(|field| field.name.clone()).collect()
            } else {
                Vec::new()
            },
            fields: types,
        })
    }

    fn local_variants(
        &self,
        id: a::TypeDeclId,
        arguments: &[Type],
        spellings: Vec<Option<String>>,
    ) -> Result<Vec<out::Variant>, String> {
        let decl = &self.krate.type_decls[id];
        if arguments.len() != decl.generics.types.len() {
            return Err(unsupported("wrong number of generic enum arguments"));
        }
        if !self.enum_instances.borrow_mut().active.insert(id) {
            return Err(unsupported("recursive enum payload"));
        }
        let parameters = arguments
            .iter()
            .cloned()
            .map(Some)
            .collect::<ParameterScope>();
        let result = self.with_callable_parameters(parameters, || {
            self.parameter_spellings.replace(spellings);
            match &decl.kind {
                a::TypeDeclKind::Enum(variants) if !variants.is_empty() => variants
                    .iter()
                    .map(|v| self.variant(v.name.clone(), &v.fields))
                    .collect(),
                a::TypeDeclKind::Struct(fields) => {
                    Ok(vec![self.variant(self.product_constructor(id)?, fields)?])
                }
                _ => Err(unsupported("enum without variants")),
            }
        });
        self.enum_instances.borrow_mut().active.remove(&id);
        result
    }

    pub(super) fn record_local_enum(
        &self,
        id: a::TypeDeclId,
        name: &str,
        arguments: Vec<Type>,
        spellings: Vec<Option<String>>,
    ) -> Result<(), String> {
        let variants = self.local_variants(id, &arguments, spellings)?;
        let mut instances = self.enum_instances.borrow_mut();
        instances.names.insert(name.into());
        let generic = if arguments.is_empty() {
            None
        } else {
            self.enums
                .get(&id)
                .or_else(|| self.generic_records.get(&id))
                .cloned()
        };
        let has_drop = self.drop_types.has_value_glue(id);
        instances.push(out::Enum {
            name: name.into(),
            has_drop,
            generic,
            arguments,
            variants,
        });
        if has_drop {
            instances.consuming.push((id, name.into()));
        }
        Ok(())
    }

    /// An inline value field delegates to its consuming contract. A
    /// structural product exposes its fields in declaration order.
    pub(super) fn field_drop(&self, ty: &a::Ty) -> Result<out::ValueDrop, String> {
        if let a::TyKind::Adt(r) = ty.kind()
            && self.drop_types.has_value_glue(r.id)
        {
            let Type::Enum { name } = self.ty(ty)? else {
                return Err(unsupported("non-enum payload cleanup"));
            };
            let function = RustDestructor::Glue(name).contract_name();
            if !self.destructors.contains_key(&r.id) {
                return Err(unsupported("enum Drop method not imported"));
            }
            return Ok(out::ValueDrop::Consume { function });
        }
        let Ok(id) = self.struct_id(ty) else {
            return self.value_drop(ty);
        };
        // Materialize only the receiver of a method. A structural
        // container delegates that job to the field with the method.
        if self.drop_types.record(id)?.has_method() {
            return self.value_drop(ty);
        }
        let (a::TyKind::Adt(r), Type::Record { name }) = (ty.kind(), self.embedded_type(ty)?)
        else {
            return Err(unsupported("record payload"));
        };
        let fields = self
            .fields(id)?
            .iter()
            .map(|field| self.field_drop(&field.ty.clone().substitute(&r.generics)))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(out::ValueDrop::Enum {
            name,
            destructor: None,
            variants: vec![(self.product_constructor(id)?, fields)],
        })
    }

    /// The library's `spec enum Option<T>` at `payload`, recorded so the
    /// import declares the instance.
    pub(super) fn option_enum(&self, payload: Type) -> Result<Type, String> {
        self.enum_instances
            .borrow_mut()
            .library("Option", vec![payload])
            .ok_or_else(|| {
                unsupported(
                    "Option of a type other than a type parameter, a supported enum or record, \
                     a vector, a box, a supported reference or a scalar",
                )
            })
    }
    /// The library's `spec enum Result<T, E>` at `ok` and `err`, recorded so
    /// the import declares the instance.
    pub(super) fn result_enum(&self, ok: Type, err: Type) -> Result<Type, String> {
        self.enum_instances
            .borrow_mut()
            .library("Result", vec![ok, err])
            .ok_or_else(|| {
                unsupported(
                    "Result of a type other than a type parameter, a supported enum or record, \
                     a vector, a box, a supported reference or a scalar",
                )
            })
    }
}
