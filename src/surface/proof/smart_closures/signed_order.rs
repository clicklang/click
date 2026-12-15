use super::*;

#[derive(Clone)]
struct Link {
    left: SyntaxTerm,
    right: SyntaxTerm,
    strict: bool,
}

impl Link {
    fn from_surface(proposition: &SyntaxProposition) -> Option<Self> {
        let comparison = surface_comparison_with_anchored_operands(proposition);
        let strict = surface_strict_parts(&comparison);
        let (left, right) = strict
            .clone()
            .or_else(|| surface_nonstrict_parts(&comparison))?;
        Some(Self {
            left,
            right,
            strict: strict.is_some(),
        })
    }

    fn surface(&self) -> SyntaxProposition {
        SyntaxProposition::Comparison {
            left: self.left.clone(),
            operator: if self.strict {
                ComparisonOperator::LessThan
            } else {
                ComparisonOperator::LessEqual
            },
            right: self.right.clone(),
        }
    }

    fn gap(left: &SyntaxTerm, right: &SyntaxTerm) -> Option<Self> {
        let left_value = Self::literal(left)?;
        let right_value = Self::literal(right)?;
        (left_value < right_value).then(|| Self {
            left: left.clone(),
            right: right.clone(),
            strict: true,
        })
    }

    fn literal(expression: &SyntaxTerm) -> Option<i32> {
        match expression {
            SyntaxTerm::IntegerLiteral(text) => text.parse().ok(),
            SyntaxTerm::ProgramExpression(ProgramExpression::Value(term)) => term
                .int32_word()?
                .literal()?
                .constant32()
                .map(|bits| bits as i32),
            SyntaxTerm::At { expression, .. } => Self::literal(expression),
            SyntaxTerm::Negate(inner) => {
                let SyntaxTerm::IntegerLiteral(text) = inner.as_ref() else {
                    return None;
                };
                i32::try_from(text.parse::<i64>().ok()?.checked_neg()?).ok()
            }
            _ => None,
        }
    }
}

fn application(
    name: &str,
    arguments: Vec<SyntaxTerm>,
    premises: Vec<SyntaxProposition>,
) -> ProofStep {
    ProofStep::ApplyPlannedTheorem {
        application: TheoremApplication {
            name: format!("click::integer::{name}"),
            arguments,
        },
        premises,
    }
}

fn retain<'a>(
    proof: Proof<'a>,
    goal: SyntaxProposition,
    step: ProofStep,
) -> Result<Proof<'a>, ClickError> {
    let kernel = proof.lower_surface_proposition(&goal, "signed order bound")?;
    if proof.facts().contains(&kernel) {
        return Ok(proof);
    }
    proof
        .driver()
        .open_have(goal)?
        .driver()
        .apply_step_then_close(step)?
        .join()
}

fn weaken<'a>(proof: Proof<'a>, link: &Link) -> Result<Proof<'a>, ClickError> {
    let goal = Link {
        strict: false,
        ..link.clone()
    };
    retain(
        proof,
        goal.surface(),
        application(
            "int32_le_of_lt",
            vec![link.left.clone(), link.right.clone()],
            vec![link.surface()],
        ),
    )
}

/// Compose the already selected path in one direction. A statement's lower
/// bounds usually share their literal lower endpoint; its upper bounds share
/// their upper endpoint. Keeping the intermediate results at the caller's
/// frontier lets the next store cite them, including inside a branch.
fn retain_bounds<'a>(
    input: &Proof<'a>,
    goal: &SyntaxProposition,
    premises: &[crate::surface::proof::smart_closures::CitedPremise],
) -> Option<Proof<'a>> {
    let requested = Link::from_surface(goal)?;
    let mut cursor = requested.left.clone();
    let mut links = Vec::new();
    let mut proof = input.clone();
    for link in premises
        .iter()
        .map(|premise| Link::from_surface(&premise.spelling))
    {
        let link = link?;
        if let Some(gap) = Link::gap(&cursor, &link.left) {
            proof = retain(proof, gap.surface(), ProofStep::CloseByFact).ok()?;
            links.push(gap);
        }
        cursor = link.right.clone();
        links.push(link);
    }
    if let Some(gap) = Link::gap(&cursor, &requested.right) {
        proof = retain(proof, gap.surface(), ProofStep::CloseByFact).ok()?;
        links.push(gap);
    }

    // Store lower bounds are non-strict. Keep their reusable prefixes in
    // that form, including when a strict input edge suffices.
    if !requested.strict {
        for link in links.iter_mut().filter(|link| link.strict) {
            proof = weaken(proof, link).ok()?;
            link.strict = false;
        }
    }
    let forward = Link::literal(&requested.left).is_some()
        || links
            .first()
            .is_some_and(|link| Link::literal(&link.left).is_some());
    if !forward {
        links.reverse();
    }
    // The selected kernel path supplies the joins. Surface operands can
    // spell one value at different program points, so the ordinary theorem
    // checker matches the actual premises for each join.
    let mut links = links.into_iter();
    let mut bound = links.next()?;
    for next in links {
        let (mut left, right) = if forward {
            (bound, next)
        } else {
            (next, bound)
        };
        let result = Link {
            left: left.left.clone(),
            right: right.right.clone(),
            strict: left.strict || right.strict,
        };
        let kernel = proof
            .lower_surface_proposition(&result.surface(), "signed order bound")
            .ok()?;
        if !proof.facts().contains(&kernel) {
            if left.strict && right.strict {
                proof = weaken(proof, &left).ok()?;
                left.strict = false;
            }
            let theorem = match (left.strict, right.strict) {
                (true, _) => "int32_lt_of_lt_of_le",
                (_, true) => "int32_lt_of_le_of_lt",
                _ => "int32_le_trans",
            };
            proof = retain(
                proof,
                result.surface(),
                application(
                    theorem,
                    vec![left.left.clone(), left.right.clone(), right.right.clone()],
                    vec![left.surface(), right.surface()],
                ),
            )
            .ok()?;
        }
        bound = result;
    }
    Some(proof)
}

impl<'a> crate::kernel::search::ProofSearch<Proof<'a>> {
    pub(in crate::surface::proof) fn retain_signed_order_bounds(
        frontier: &Proof<'a>,
        goal: &SyntaxProposition,
        minimum_edges: usize,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("retain_signed_order_bounds");
        Link::from_surface(goal)?;
        let kernel = frontier
            .lower_surface_proposition(goal, "signed order bound")
            .ok()?;
        if frontier.facts().contains(&kernel) {
            return None;
        }
        // A reusable prefix needs just one transitivity application. The
        // minimum length only governs discovery of a fresh chain.
        let context = frontier.facts().assumptions();
        let path =
            crate::kernel::search::ProofSearch::signed_lower_bound_extension(context, &kernel)
                .or_else(|| {
                    crate::kernel::search::ProofSearch::signed_order_chain_premises(
                        context, &kernel,
                    )
                    .filter(|path| path.len() >= minimum_edges)
                })?;
        let premises = Self::resolve_solve_premises_unmeasured(frontier, &path, &[])?
            .into_iter()
            .map(|(kernel, spelling)| CitedPremise { kernel, spelling })
            .collect::<Vec<_>>();
        let proof = retain_bounds(frontier, goal, &premises)?;
        retain(proof, goal.clone(), ProofStep::CloseByFact).ok()
    }

    pub(super) fn close_selected_signed_order(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("close_selected_signed_order");
        let goal_spelling = input.goal_spelling();
        let proof = retain_bounds(input, goal_spelling.as_ref()?, premises)?;
        if proof.is_complete() {
            Some(proof)
        } else {
            proof.driver().apply_step(ProofStep::CloseByFact).ok()
        }
    }
}

/// One fixed order law surrounding a library step. Both applications
/// consume explicit evidence and replay as ordinary applications.
#[derive(Clone)]
pub(super) struct Adaptation {
    pub(super) before: bool,
    pub(super) law: TheoremApplication,
    pub(super) intermediate: SyntaxProposition,
}

pub(super) struct Bounds {
    inputs: Vec<Link>,
    goal: Option<Link>,
}

impl Bounds {
    pub(super) fn new(
        proof: &Proof<'_>,
        cited: Option<&[CitedPremise]>,
        premises: &[&SyntaxProposition],
        goal: &SyntaxProposition,
    ) -> Self {
        let signed = |p: &Proposition| {
            matches!(
                p.written_machine_comparison(),
                Some((MachineIntegerType::Int32, _, _, true))
            )
        };
        let Some(cited) = cited else {
            return Self {
                inputs: vec![],
                goal: None,
            };
        };
        // A named or written conjunction supplies the same order links
        // as separate citations. Keep the original evidence for replay.
        let mut inputs = Vec::new();
        let mut pending = Vec::new();
        for (fact, &source) in cited.iter().zip(premises) {
            pending.push((&fact.kernel, source));
            while let Some((kernel, surface)) = pending.pop() {
                if crate::instrumentation::deadline_exceeded_with_work(1) {
                    return Self {
                        inputs: vec![],
                        goal: None,
                    };
                }
                if let (Proposition::And(a, b), SyntaxProposition::And(left, right)) =
                    (kernel, surface)
                {
                    pending.push((b, right));
                    pending.push((a, left));
                } else if signed(kernel)
                    && let Some(link) = Link::from_surface(surface)
                {
                    inputs.push(link);
                }
            }
        }
        let goal = proof
            .goal()
            .filter(|p| signed(p))
            .and_then(|_| Link::from_surface(goal))
            .filter(|link| {
                !link.strict
                    && (Link::literal(&link.left).is_some() || Link::literal(&link.right).is_some())
            });
        Self { inputs, goal }
    }

    pub(super) fn applicable(&self, matched: bool) -> bool {
        self.goal.is_some() || (matched && self.has_inputs())
    }

    pub(super) fn has_inputs(&self) -> bool {
        !self.inputs.is_empty()
    }

    // A stronger bound has the same indexed shape. Substitute the
    // theorem's literal endpoint and infer arguments from the other side.
    pub(super) fn output(&self, conclusion: &SyntaxProposition) -> Option<Adaptation> {
        let goal = self.goal.as_ref()?;
        let (left, right) = surface_nonstrict_parts(conclusion)?;
        let mut bound = goal.clone();
        let middle = if Link::gap(&goal.left, &left).is_some() {
            bound.left = left.clone();
            left
        } else {
            Link::gap(&right, &goal.right)?;
            bound.right = right.clone();
            right
        };
        Some(Adaptation {
            before: false,
            law: Self::transitive(goal, middle),
            intermediate: bound.surface(),
        })
    }

    fn transitive(goal: &Link, middle: SyntaxTerm) -> TheoremApplication {
        TheoremApplication {
            name: "click::integer::int32_le_trans".into(),
            arguments: vec![goal.left.clone(), middle, goal.right.clone()],
        }
    }

    fn bridge(&self, goal: &Link) -> Option<TheoremApplication> {
        if crate::instrumentation::deadline_exceeded_with_work(self.inputs.len()) {
            return None;
        }
        // Index just the cited edges ending at this bound. Never enumerate
        // pairs of facts or extend a path beyond one intermediate operand.
        let mut ends = std::collections::HashSet::new();
        let mut strict = false;
        let mut lower = None;
        for edge in &self.inputs {
            if edge.right != goal.right {
                continue;
            }
            if edge.left == goal.left {
                if !edge.strict {
                    // This requirement is already supplied. Reserve the
                    // single adaptation for another conjunct.
                    return None;
                }
                strict = true;
            } else if !edge.strict {
                if Link::gap(&goal.left, &edge.left).is_some() {
                    lower = Some(&edge.left);
                }
                ends.insert(&edge.left);
            }
        }
        if strict {
            return Some(TheoremApplication {
                name: "click::integer::int32_le_of_lt".into(),
                arguments: vec![goal.left.clone(), goal.right.clone()],
            });
        }
        if let Some(middle) = lower {
            return Some(Self::transitive(goal, middle.clone()));
        }
        self.inputs
            .iter()
            .find(|edge| {
                !edge.strict
                    && edge.left == goal.left
                    && (ends.contains(&edge.right) || Link::gap(&edge.right, &goal.right).is_some())
            })
            .map(|edge| Self::transitive(goal, edge.right.clone()))
    }

    pub(super) fn input(
        &self,
        theorem: &TheoremDefinition,
        application: &TheoremApplication,
    ) -> Option<Adaptation> {
        let bindings = theorem
            .parameters()
            .iter()
            .zip(&application.arguments)
            .map(|(p, argument)| (p.name().to_owned(), argument.clone()))
            .collect::<BTreeMap<_, _>>();
        // Descend only through top-level conjunctions. Application still
        // checks the complete requirement against the augmented citations.
        let mut clauses = theorem.requires().iter().filter_map(|r| r.proposition());
        let mut pending = Vec::new();
        while let Some(source) = pending.pop().or_else(|| clauses.next()) {
            if crate::instrumentation::deadline_exceeded_with_work(1) {
                return None;
            }
            match source {
                SyntaxProposition::And(left, right) => {
                    pending.push(right.as_ref());
                    pending.push(left.as_ref());
                    continue;
                }
                SyntaxProposition::Comparison {
                    operator: ComparisonOperator::LessEqual | ComparisonOperator::GreaterEqual,
                    ..
                } => {}
                _ => continue,
            }
            let intermediate = substitute_click_proposition(source, &bindings).ok()?;
            let goal = Link::from_surface(&intermediate)?;
            if let Some(law) = self.bridge(&goal) {
                return Some(Adaptation {
                    before: true,
                    law,
                    intermediate,
                });
            }
        }
        None
    }
}
