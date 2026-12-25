//! A law is a theorem schema with an extra bound requirement. Declarations
//! give no unconditional facts. Relate the named proof to the instance by
//! lowering both statements at the same typed parameter slots.
use super::*;

pub(super) fn prepare(file: &mut ClickFile) {
    if !file
        .bounds
        .instances
        .values()
        .flat_map(|table| table.values())
        .any(|i| !i.laws.is_empty())
    {
        return;
    }
    let catalog = std::sync::Arc::make_mut(&mut file.bounds);
    catalog.proof_order = file
        .theorem_definitions
        .iter()
        .enumerate()
        .map(|(i, proof)| (proof.name().to_owned(), i))
        .collect();
    for instance in catalog
        .instances
        .values_mut()
        .flat_map(|table| table.values_mut())
    {
        // Imported proofs precede all local declarations. The module linker
        // offsets local ranks when it appends one checked module to another.
        instance.sealed_after = instance
            .laws
            .values()
            .filter_map(|name| catalog.proof_order.get(name))
            .copied()
            .max();
    }
}

// Applying any theorem requires the evidence for *all* its concrete bounds.
// This includes helper theorems which themselves apply a law. Checking only
// direct applications would allow a proof to use itself through such a helper.
pub(in crate::surface) fn check_proofs(
    definitions: SpecDefinitions<'_>,
    required: &TypeBounds,
    substitution: &generics::TypeSubstitution,
) -> Result<(), String> {
    let catalog = &definitions.functions.bounds;
    let Some(current) = definitions
        .proving
        .and_then(|name| catalog.proof_order.get(name))
    else {
        return Ok(());
    };
    for (parameter, bounds) in required {
        let ty = &substitution[parameter];
        if generics::forwarded_parameter(ty).is_some() {
            continue;
        }
        for owner in bounds {
            if owner == "Packable" {
                continue;
            }
            // The prelude was proved separately. Only the named proofs
            // in this linked module have a comparable declaration order.
            instrumentation::record_deterministic_work(1);
            let key = lowering::click_type_to_algebraic_value_type(ty)?;
            if let Some(last) = catalog
                .instances
                .get(owner)
                .and_then(|table| table.get(&key))
                .and_then(|instance| instance.sealed_after)
                && *current <= last
            {
                return Err(format!(
                    "instance `{owner}<{}>` is unavailable until its laws are proved (circular or forward justification)",
                    validation::describe_click_type(ty)
                ));
            }
        }
    }
    Ok(())
}

fn parameter_types(theorem: &TheoremDefinition) -> Vec<ClickType> {
    theorem
        .parameters()
        .iter()
        .map(|parameter| {
            let mut ty = parameter.click_type().clone();
            generics::normalize_argument(&mut ty);
            ty
        })
        .collect()
}

pub(in crate::surface) fn validate_laws<'a>(
    file: &ClickFile,
    local: &ClickFile,
    definitions: SpecDefinitions<'_>,
    independent: &BTreeSet<String>,
    theorems: impl Iterator<Item = &'a TheoremDefinition>,
) -> Result<(), ClickError> {
    if local.bounds.instances.is_empty()
        && !local
            .bounds
            .declarations
            .values()
            .any(|b| !b.laws.is_empty())
    {
        return Ok(());
    }
    let theorems = theorems.map(|t| (t.name(), t)).collect::<BTreeMap<_, _>>();
    for law in local
        .theorem_definitions()
        .iter()
        .filter(|t| t.is_bound_law())
    {
        let mut calls = MemoryCalls {
            mode: MemoryScan::Reads,
            names: Vec::new(),
        };
        for proposition in law
            .requires()
            .iter()
            .filter_map(|r| match r {
                Requirement::Proposition(p) => Some(p),
                _ => None,
            })
            .chain(law.ensures().iter().filter_map(|e| match e.ensure() {
                Ensure::Proposition(p) => Some(p),
                _ => None,
            }))
        {
            if click_proposition_reads_memory(proposition, &mut calls) {
                return Err(ClickError::new(format!(
                    "law `{}` must be independent of memory",
                    law.name()
                )));
            }
        }
        if calls
            .names
            .iter()
            .any(|name| !independent.contains(generic_instance_source_name(name)))
        {
            return Err(ClickError::new(format!(
                "law `{}` calls an operation that can read memory",
                law.name()
            )));
        }
    }
    for (owner, table) in &local.bounds.instances {
        let class = file.bounds.declaration(owner).expect("checked bound");
        for instance in table.values() {
            let ty = &instance.ty;
            let substitution =
                generics::TypeSubstitution::from([(class.parameter.clone(), ty.clone())]);
            for slot in instance.laws.keys() {
                if !class.laws.contains(slot) {
                    return Err(ClickError::new(format!("unknown law `{owner}::{slot}`")));
                }
            }
            for slot in &class.laws {
                let name = format!("{owner}::{slot}");
                let description =
                    format!("law `{name}` for `{}`", validation::describe_click_type(ty));
                let witness = instance
                    .laws
                    .get(slot)
                    .ok_or_else(|| ClickError::new(format!("missing proof of {description}")))?;
                let actual = theorems.get(witness.as_str()).ok_or_else(|| {
                    ClickError::new(format!("unknown theorem `{witness}` for {description}"))
                })?;
                let law = theorems[name.as_str()];
                let expected = generics::instantiate_theorem_statement(law, &substitution)
                    .map_err(ClickError::new)?;
                if !matches!(
                    actual.kind,
                    TheoremKind::Proved | TheoremKind::InterfaceExport
                ) || actual.executes.is_some()
                    || !actual.type_parameters().is_empty()
                    || parameter_types(actual) != parameter_types(&expected)
                    || actual.requires().len() != expected.requires().len()
                    || actual.ensures().len() != expected.ensures().len()
                    || actual
                        .requires()
                        .iter()
                        .any(|r| !matches!(r, Requirement::Proposition(_)))
                    || actual.ensures().iter().any(|e| {
                        e.condition.is_some() || !matches!(e.ensure(), Ensure::Proposition(_))
                    })
                    || !proof::same_law_statement(&expected, actual, definitions)?
                {
                    return Err(ClickError::new(format!(
                        "theorem `{witness}` does not establish {description} with exactly its parameters, premises and conclusions"
                    )));
                }
            }
        }
    }
    Ok(())
}
