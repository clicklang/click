//! The outer type constructor uniquely determines a generic instance.
//! Every premise is about an immediate argument. Selection has neither
//! candidate search nor a rule which can grow the type being checked.
use super::*;

/// Check the evidence tree once per receiver position. Two bounds on a
/// constructor can require the same bound on the same child. Merge their
/// demands before descending, including when checking law proof order.
pub(in crate::surface) fn visit<'a>(
    required: &TypeBound,
    ty: &ClickType,
    select: &mut impl FnMut(&str, &ClickType) -> Result<Option<&'a Instance>, String>,
) -> Result<(), String> {
    walk(required, ty, &mut |name, ty, children| {
        let Some(instance) = select(name, ty)? else {
            return Ok(());
        };
        let arguments = instance.arguments(ty)?;
        for (i, (p, argument)) in instance.type_parameters.iter().zip(arguments).enumerate() {
            if let Some(bounds) = instance.type_bounds.get(p) {
                instrumentation::record_deterministic_work(bounds.len());
                children
                    .entry(i)
                    .or_insert_with(|| (argument, TypeBound::new()))
                    .1
                    .extend(bounds.iter().cloned());
            }
        }
        Ok(())
    })
}

/// Evidence and law observations both descend to immediate arguments.
/// Merge repeated requests at each position before visiting that child.
pub(super) fn walk<'t, E>(
    required: &TypeBound,
    ty: &'t ClickType,
    select: &mut impl FnMut(
        &str,
        &'t ClickType,
        &mut BTreeMap<usize, (&'t ClickType, TypeBound)>,
    ) -> Result<(), E>,
) -> Result<(), E> {
    let mut children = BTreeMap::new();
    // Prefer a diagnostic about a written native family to one about
    // its implicit IntRange or Packable parent.
    let native = ["uintn", "intn"];
    let names = native.into_iter().filter(|n| required.contains(*n)).chain(
        required
            .iter()
            .map(String::as_str)
            .filter(|n| !native.contains(n)),
    );
    for name in names {
        instrumentation::record_deterministic_work(1);
        select(name, ty, &mut children)?;
    }
    for (ty, bounds) in children.into_values() {
        walk(&bounds, ty, select)?;
    }
    Ok(())
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(in crate::surface) struct InstanceTable {
    concrete: BTreeMap<AlgebraicValueType, Instance>,
    // Reserve a constructor on the first concrete use too. Then overlap
    // checking is a lookup in either declaration order, even on import.
    constructors: BTreeMap<String, Option<Instance>>,
}

impl InstanceTable {
    pub fn values(&self) -> impl Iterator<Item = &Instance> {
        self.concrete
            .values()
            .chain(self.constructors.values().flatten())
    }

    pub(super) fn values_mut(&mut self) -> impl Iterator<Item = &mut Instance> {
        self.concrete
            .values_mut()
            .chain(self.constructors.values_mut().flatten())
    }

    pub(super) fn exact(&self, key: &AlgebraicValueType) -> Option<&Instance> {
        self.concrete.get(key)
    }

    pub(super) fn family(&self, ty: &ClickType) -> Option<&Instance> {
        match ty {
            ClickType::Algebraic(app) if !app.rigid => self.constructors.get(&app.name)?.as_ref(),
            _ => None,
        }
    }

    pub(super) fn insert(&mut self, owner: &str, instance: Instance) -> Result<(), ClickError> {
        use std::collections::btree_map::Entry;
        instrumentation::record_deterministic_work(1);
        let ty = &instance.ty;
        if let ClickType::Algebraic(app) = ty
            && !app.arguments.is_empty()
        {
            let entry = self.constructors.entry(app.name.clone());
            match entry {
                Entry::Vacant(e) if !instance.type_parameters.is_empty() => {
                    e.insert(Some(instance));
                    return Ok(());
                }
                Entry::Vacant(e) => {
                    e.insert(None);
                }
                Entry::Occupied(e) if e.get().is_some() || !instance.type_parameters.is_empty() => {
                    return Err(declaration_error(format!(
                        "overlapping instances of `{owner}` for constructor `{}`",
                        app.name
                    )));
                }
                Entry::Occupied(_) => {}
            }
        }
        let key = lowering::click_type_to_algebraic_value_type(ty).map_err(declaration_error)?;
        match self.concrete.entry(key) {
            Entry::Vacant(entry) => {
                entry.insert(instance);
                Ok(())
            }
            Entry::Occupied(previous) => {
                let locations = match (&previous.get().at.0, &instance.at.0) {
                    (Some(first), Some(second)) => format!(" at {first} and {second}"),
                    _ => String::new(),
                };
                Err(declaration_error(format!(
                    "conflicting instances of `{owner}<{}>`{locations}",
                    validation::describe_click_type(ty)
                )))
            }
        }
    }
}

pub(in crate::surface) struct Implementation<'a, 'ty> {
    pub instance: &'a Instance,
    pub name: &'a str,
    pub arguments: &'ty [ClickType],
}

impl Implementation<'_, '_> {
    pub fn substitution(
        &self,
        parameters: &[String],
    ) -> Result<generics::TypeSubstitution, String> {
        generics::explicit_substitution("implementation", self.name, parameters, self.arguments)
    }
}

impl Instance {
    pub(in crate::surface) fn arguments<'t>(
        &self,
        ty: &'t ClickType,
    ) -> Result<&'t [ClickType], String> {
        if self.type_parameters.is_empty() {
            return Ok(&[]);
        }
        match ty {
            ClickType::Algebraic(app) if app.arguments.len() == self.type_parameters.len() => {
                Ok(&app.arguments)
            }
            _ => Err(format!(
                "wrong number of type arguments for instance at `{}`",
                validation::describe_click_type(ty)
            )),
        }
    }

    // An implementation is checked at the instance's own parameters.
    // Parameter names are private to a declaration. Only positions matter.
    pub(super) fn witness(
        &self,
        name: &str,
        parameters: &[String],
        bounds: &TypeBounds,
    ) -> Result<generics::TypeSubstitution, ClickError> {
        if parameters.len() != self.type_parameters.len() {
            return Err(declaration_error(format!(
                "implementation `{name}` must define the signature with {} type parameter(s) at `{}`",
                self.type_parameters.len(),
                validation::describe_click_type(&self.ty)
            )));
        }
        let mut substitution = generics::TypeSubstitution::new();
        for (formal, actual) in parameters.iter().zip(&self.type_parameters) {
            if let Some(required) = bounds.get(formal) {
                for member in required {
                    if !self
                        .type_bounds
                        .get(actual)
                        .is_some_and(|set| set.contains(member))
                    {
                        return Err(declaration_error(format!(
                            "implementation `{name}` requires the stronger bound `{actual}: {member}`"
                        )));
                    }
                }
            }
            substitution.insert(formal.clone(), ClickType::Parameter(actual.clone()));
        }
        Ok(substitution)
    }
}
