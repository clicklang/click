//! Pure bounds are selected by declaration and normalized logical type.
//! The module linker has already given each visible name a unique owner.
use super::*;
use crate::kernel::AlgebraicValueType;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Bound {
    pub parameter: String,
    pub parents: TypeBound,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Instance {
    pub ty: ClickType,
    pub at: Option<SourcePosition>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Catalog {
    pub declarations: BTreeMap<String, Bound>,
    pub instances: BTreeMap<String, BTreeMap<AlgebraicValueType, Instance>>,
}

/// A malformed bound or instance declaration is a type error in the source.
fn declaration_error(message: impl Into<String>) -> ClickError {
    ClickError::new(message).with_kind(ClickErrorKind::Type)
}

fn builtin(name: &str) -> bool {
    matches!(name, "Packable" | "uintn")
}

impl Catalog {
    pub fn is_empty(&self) -> bool {
        self.declarations.is_empty() && self.instances.is_empty()
    }

    pub fn declare(&mut self, name: String, bound: Bound) -> Result<(), ClickError> {
        if builtin(&name) {
            return Err(declaration_error(format!(
                "cannot redefine built-in bound `{name}`"
            )));
        }
        if self.declarations.insert(name.clone(), bound).is_some() {
            return Err(declaration_error(format!(
                "duplicate bound declaration `{name}`"
            )));
        }
        Ok(())
    }

    pub fn insert(&mut self, name: String, mut instance: Instance) -> Result<(), ClickError> {
        if builtin(&name) {
            return Err(declaration_error(format!(
                "cannot declare an instance of built-in bound `{name}`"
            )));
        }
        generics::normalize_argument(&mut instance.ty);
        let key = lowering::click_type_to_algebraic_value_type(&instance.ty)
            .map_err(declaration_error)?;
        instrumentation::record_deterministic_work(1);
        let table = self.instances.entry(name.clone()).or_default();
        match table.entry(key) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(instance);
                Ok(())
            }
            std::collections::btree_map::Entry::Occupied(previous) => {
                let locations = match (&previous.get().at, &instance.at) {
                    (Some(first), Some(second)) => format!(" at {first} and {second}"),
                    _ => String::new(),
                };
                Err(declaration_error(format!(
                    "conflicting instances of `{name}<{}>`{locations}",
                    validation::describe_click_type(&instance.ty)
                )))
            }
        }
    }

    pub fn import(&mut self, source: &Self) -> Result<(), ClickError> {
        for (name, bound) in &source.declarations {
            self.declare(name.clone(), bound.clone())?;
        }
        for (name, table) in &source.instances {
            for instance in table.values() {
                self.insert(name.clone(), instance.clone())?;
            }
        }
        Ok(())
    }

    pub fn instance(&self, name: &str, ty: &ClickType) -> Result<&Instance, String> {
        instrumentation::record_deterministic_work(1);
        let key = lowering::click_type_to_algebraic_value_type(ty)?;
        self.instances
            .get(name)
            .and_then(|table| table.get(&key))
            .ok_or_else(|| {
                format!(
                    "type `{}` has no instance of `{name}`",
                    validation::describe_click_type(ty)
                )
            })
    }
}

/// Resolve parents once at the declaration. A call forwards the selected
/// slot directly, regardless of the number of other bounds on its caller.
pub(super) fn resolve(file: &mut ClickFile, imports: Option<&ClickFile>) -> Result<(), ClickError> {
    let visible = |name: &str| {
        file.bounds
            .declarations
            .get(name)
            .or_else(|| imports?.bounds.declarations.get(name))
            .ok_or_else(|| declaration_error(format!("unknown bound `{name}`")))
    };
    for (name, declaration) in &file.bounds.declarations {
        for parent in &declaration.parents {
            if !builtin(parent) && !visible(parent)?.parents.is_empty() {
                return Err(declaration_error(format!(
                    "bound `{name}` cannot extend `{parent}`: cyclic or nested parents"
                )));
            }
        }
    }
    for required in file
        .click_function_definitions
        .iter_mut()
        .map(|f| &mut f.type_bounds)
        .chain(
            file.predicate_definitions
                .iter_mut()
                .map(|p| &mut p.type_bounds),
        )
        .chain(
            file.theorem_definitions
                .iter_mut()
                .map(|t| &mut t.type_bounds),
        )
        .flat_map(|bounds| bounds.values_mut())
    {
        let mut parents = TypeBound::new();
        for name in required.iter() {
            if !builtin(name) {
                parents.extend(visible(name)?.parents.iter().cloned());
            }
        }
        required.extend(parents);
    }
    Ok(())
}

pub(super) fn check_parents(
    file: &ClickFile,
    local: &ClickFile,
    datatypes: &crate::kernel::DatatypeDeclarations,
) -> Result<(), ClickError> {
    if local.bounds.instances.is_empty() {
        return Ok(());
    }
    let owned_types = local
        .algebraic_type_definitions
        .iter()
        .map(|ty| ty.name())
        .collect::<BTreeSet<_>>();
    for (name, table) in &local.bounds.instances {
        let declaration = file
            .bounds
            .declarations
            .get(name)
            .ok_or_else(|| declaration_error(format!("unknown bound `{name}`")))?;
        for instance in table.values() {
            let ty = &instance.ty;
            if !local.bounds.declarations.contains_key(name)
                && !matches!(ty, ClickType::Algebraic(app) if owned_types.contains(app.name.as_str()))
            {
                return Err(declaration_error(format!(
                    "an instance of `{name}` must be declared by the owner of the bound or the type"
                )));
            }
            generics::check_requirements(
                &declaration.parents,
                ty,
                datatypes,
                &file.bounds,
                &NO_TYPE_BOUNDS,
            )
            .map_err(declaration_error)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod scaling_tests {
    include!("../scaling_tests/surface/bounds.rs");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn project(declarations: &str, entry: &str) -> Result<ClickFile, ClickError> {
        let project = ClickProject::new(
            "client.click",
            [
                ClickModuleSource::new("bounds.click", declarations, []),
                ClickModuleSource::new(
                    "client.click",
                    format!("import \"bounds.click\";\n{entry}"),
                    ["bounds.click".to_owned()],
                ),
            ],
        );
        modules::resolve_click_project(&project, &[])
    }

    #[test]
    fn imported_binder_accepts_an_instance_owned_by_the_client_type() {
        project(
            "bound Tag<T> {} function marked<T: Tag>(x: T) -> T { x }",
            "spec enum Local { A, B } instance Tag<Local> {}
             function client(x: Local) -> Local { marked(x) }",
        )
        .unwrap();
        let error = project(
            "bound Tag<T> {} spec enum Foreign { A, B }",
            "instance Tag<Foreign> {}",
        )
        .unwrap_err();
        assert!(
            error.message().contains("owner of the bound or the type"),
            "{error}"
        );
    }

    #[test]
    fn malformed_bounds_are_refused_before_any_calls() {
        for (source, expected) in [
            ("bound B<T> extends B<T> {}", "cyclic"),
            (
                "bound B<T> extends C<T> {} bound C<T> extends B<T> {}",
                "cyclic",
            ),
            ("bound B<T> extends C<T>, C<T> {}", "duplicate parent"),
            ("bound B<T> extends Missing<T> {}", "unknown bound"),
            (
                "theorem f<T: Missing>() { ensures 0 == 0; }",
                "unknown bound",
            ),
            ("bound B<T> {} instance B<Missing> {}", "unknown"),
            ("bound uintn<T> {}", "built-in"),
            ("instance Packable<uint32> {}", "built-in"),
            (
                "function f<T: Packable + Packable>(x: T) -> T { x }",
                "duplicate bound",
            ),
        ] {
            let error = parser::parse(source).unwrap_err();
            assert!(error.message().contains(expected), "{source}: {error}");
        }
    }
}
