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
        visit_requirements(bounds, ty, &mut |owner, ty| {
            if generics::forwarded_parameter(ty).is_some() || owner == "Packable" {
                return Ok(None);
            }
            // Only local and imported instances have comparable ranks.
            let Some(table) = catalog.instances.get(owner) else {
                return Ok(None);
            };
            let instance = if let Some(family) = table.family(ty) {
                Some(family)
            } else {
                table.exact(&lowering::click_type_to_algebraic_value_type(ty)?)
            };
            if let Some(last) = instance.and_then(|i| i.sealed_after)
                && *current <= last
            {
                return Err(format!(
                    "instance `{owner}<{}>` is unavailable until its laws are proved (circular or forward justification)",
                    validation::describe_click_type(ty)
                ));
            }
            Ok(instance)
        })?;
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

/// Check immediate observations and ordinary function calls. The same
/// dependency graph as the cycle check handles predicate applications,
/// including Boolean guards and slots passed through generic helpers.
fn check_reads(
    proposition: &SyntaxProposition,
    definitions: SpecDefinitions<'_>,
    independent: &BTreeSet<String>,
) -> Result<(), &'static str> {
    let mut calls = MemoryCalls {
        mode: MemoryScan::Reads,
        names: Vec::new(),
        allow_predicates: true,
    };
    if click_proposition_reads_memory(proposition, &mut calls) {
        return Err("must be independent of memory");
    }
    if calls.names.iter().any(|name| {
        definitions.predicates.get(name).is_none()
            && !independent.contains(generic_instance_source_name(name))
    }) {
        return Err("calls an operation that can read memory");
    }
    Ok(())
}

struct Observations<'a, 'env> {
    graph: Dependencies<'a>,
    definitions: SpecDefinitions<'env>,
    independent: &'env BTreeSet<String>,
    checked: BTreeSet<&'a str>,
    required: BTreeMap<&'a str, TypeBound>,
}

impl<'a> Observations<'a, '_> {
    fn check_predicates(&mut self, mut pending: Vec<&'a str>) -> Result<(), &'a str> {
        while let Some(name) = pending.pop() {
            if !self.checked.insert(name) {
                continue;
            }
            instrumentation::record_deterministic_work(1);
            let body = self
                .definitions
                .predicates
                .get(name)
                .and_then(PredicateDefinition::body)
                .ok_or(name)?;
            check_reads(body, self.definitions, self.independent).map_err(|_| name)?;
            pending.extend(self.graph.edges[name].iter().copied());
        }
        Ok(())
    }

    fn schema(&mut self, law: &'a TheoremDefinition) -> Result<(), ClickError> {
        let name = law.name();
        let (owner, _) = name.split_once("::").expect("qualified law");
        self.graph.declare(name, law.type_parameters());
        let propositions = law
            .requires()
            .iter()
            .filter_map(|r| match r {
                Requirement::Proposition(p) => Some(p),
                _ => None,
            })
            .chain(law.ensures().iter().filter_map(|e| match e.ensure() {
                Ensure::Proposition(p) => Some(p),
                _ => None,
            }));
        for proposition in propositions {
            check_reads(proposition, self.definitions, self.independent)
                .map_err(|reason| ClickError::new(format!("law `{name}` {reason}")))?;
            validation::collect_operation_calls(
                validation::AnalysisInput::Proposition(proposition),
                name,
                &mut self.graph,
            )?;
        }
        self.check_predicates(self.graph.edges[name].iter().copied().collect())
            .map_err(|callee| {
                ClickError::new(format!(
                    "law `{name}` must be independent of memory, but `{callee}` can read it"
                ))
            })?;
        if let Some(demands) = self.graph.demands.get(name) {
            self.required
                .entry(owner)
                .or_default()
                .extend(demands.iter().map(|(_, member)| (*member).to_owned()));
        }
        Ok(())
    }

    /// A child slot is pure only when its own evidence guarantees the
    /// same observation. This is induction on the receiver type, including
    /// when a law mentions a parent slot. A bare predicate bound supplies
    /// no memory guarantee.
    fn instance(
        &mut self,
        catalog: &'a Catalog,
        owner: &str,
        instance: &Instance,
    ) -> Result<(), ClickError> {
        let Some(required) = self.required.get(owner).cloned() else {
            return Ok(());
        };
        instances::walk(&required, &instance.ty, &mut |member, ty, children| {
            let observed = |name: &str| {
                ClickError::new(format!(
                    "`{member}` occurs in a law and must be independent of memory, but `{name}` can read it"
                ))
            };
            if let Some(p) = generics::forwarded_parameter(ty) {
                if !instance.type_bounds.get(p).into_iter().flatten().any(|b| {
                    self.required
                        .get(b.as_str())
                        .is_some_and(|set| set.contains(member))
                }) {
                    return Err(observed(member));
                }
                return Ok(());
            }
            let target = catalog
                .select(Operation::Predicate, member, |_| Some(ty), None)
                .map_err(declaration_error)?
                .ok_or_else(|| declaration_error(format!("missing predicate `{member}`")))?;
            self.check_predicates(vec![target.name]).map_err(observed)?;
            for &(slot, child_member) in self.graph.demands.get(target.name).into_iter().flatten() {
                let child = target
                    .arguments
                    .get(slot)
                    .ok_or_else(|| observed(child_member))?;
                children
                    .entry(slot)
                    .or_insert_with(|| (child, TypeBound::new()))
                    .1
                    .insert(child_member.to_owned());
            }
            Ok(())
        })
    }
}

pub(in crate::surface) fn validate_laws<'a>(
    file: &'a ClickFile,
    local: &ClickFile,
    definitions: SpecDefinitions<'_>,
    independent: &BTreeSet<String>,
    graph: Dependencies<'a>,
    theorems: impl Iterator<Item = &'a TheoremDefinition>,
) -> Result<(), ClickError> {
    if local.bounds.instances.is_empty() && !local.bounds.has_laws() {
        return Ok(());
    }
    let theorems = theorems.map(|t| (t.name(), t)).collect::<BTreeMap<_, _>>();
    let mut observations = Observations {
        graph,
        definitions,
        independent,
        checked: BTreeSet::new(),
        required: BTreeMap::new(),
    };
    if local.bounds.has_laws() {
        for law in theorems.values().filter(|t| t.is_bound_law()) {
            observations.schema(law)?;
        }
    }
    for (owner, table) in &local.bounds.instances {
        let class = file.bounds.declaration(owner).expect("checked bound");
        for instance in table.values() {
            let ty = &instance.ty;
            observations.instance(&file.bounds, owner, instance)?;
            if class.laws.is_empty() && instance.laws.is_empty() {
                continue;
            }
            // Compare both statements at the same arbitrary child types.
            // A proof about one particular payload cannot stand for them.
            let rigid = instance
                .type_parameters
                .iter()
                .map(|p| {
                    (
                        p.clone(),
                        ClickType::Algebraic(AlgebraicTypeApplication {
                            name: p.clone(),
                            rigid: true,
                            arguments: Vec::new(),
                        }),
                    )
                })
                .collect::<generics::TypeSubstitution>();
            let receiver =
                generics::instantiate_click_type(ty, &rigid).map_err(declaration_error)?;
            let substitution =
                generics::TypeSubstitution::from([(class.parameter.clone(), receiver)]);
            let scope = SpecDefinitions {
                type_bounds: &instance.type_bounds,
                ..definitions
            };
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
                let mut arguments =
                    instance.witness(witness, actual.type_parameters(), &actual.type_bounds)?;
                for ty in arguments.values_mut() {
                    *ty =
                        generics::instantiate_click_type(ty, &rigid).map_err(declaration_error)?;
                }
                let actual = generics::instantiate_theorem_statement(actual, &arguments)
                    .map_err(declaration_error)?;
                if !matches!(
                    actual.kind,
                    TheoremKind::Proved | TheoremKind::InterfaceExport
                ) || actual.executes.is_some()
                    || parameter_types(&actual) != parameter_types(&expected)
                    || actual.requires().len() != expected.requires().len()
                    || actual.ensures().len() != expected.ensures().len()
                    || actual
                        .requires()
                        .iter()
                        .any(|r| !matches!(r, Requirement::Proposition(_)))
                    || actual.ensures().iter().any(|e| {
                        e.condition.is_some() || !matches!(e.ensure(), Ensure::Proposition(_))
                    })
                    || !proof::same_law_statement(&expected, &actual, scope)?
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
