//! Iterative lexical binding chains with retained machine values.
use super::*;

type Values = crate::persistent::PersistentMap<BindingName, KernelTerm>;

/// How many enclosing symbolic folds bind a name in one role: accumulator
/// (`0`) or item (`1`).
pub(super) type FoldBinders = crate::persistent::PersistentMap<(BindingName, u64), u64>;

/// Fold and match bodies share one lexical handoff. Program-local fold
/// bindings keep their existing C state semantics; selected match fields keep
/// their common roots. Integer binders remain in the evaluator's typed stack.
pub(super) struct Scope<'a> {
    state: ExecutionState,
    algebraic: std::borrow::Cow<'a, BTreeMap<BindingName, AlgebraicTerm>>,
    values: Values,
    loop_entry_state: Option<&'a ExecutionState>,
    fold_binders: FoldBinders,
}

impl<'a> Scope<'a> {
    pub(super) fn new<'n>(
        parent: SpecScope<'a>,
        names: impl IntoIterator<Item = &'n BindingName>,
    ) -> Self {
        Self {
            state: parent.state.clone(),
            algebraic: std::borrow::Cow::Borrowed(parent.algebraic_bindings),
            values: parent.without_values(names),
            loop_entry_state: parent.loop_entry_state,
            fold_binders: parent.fold_binders.cloned().unwrap_or_default(),
        }
    }

    /// The variables a symbolic fold binds for its accumulator and item,
    /// distinct from those of every symbolic fold around it.
    pub(super) fn enter_symbolic_fold(&mut self, names: [&BindingName; 2]) -> [Variable; 2] {
        [(names[0], 0), (names[1], 1)].map(|(name, role)| {
            crate::instrumentation::record_deterministic_work(1);
            let key = (name.clone(), role);
            let level = self.fold_binders.get(&key).copied().unwrap_or(0);
            self.fold_binders.insert(key, level + 1);
            spec_fold_bound_variable(name, role, level)
        })
    }

    pub(super) fn bind_field(&mut self, name: &BindingName, value: &AlgebraicFieldResult) {
        match value {
            AlgebraicFieldResult::Shared(root) if root.requires_native_argument_input() => {
                self.bind_native_field(name, &value.clone().into_native());
            }
            AlgebraicFieldResult::Shared(root) if root.ty() != &KernelType::Integer => {
                self.values.insert(name.to_owned(), root.clone());
            }
            AlgebraicFieldResult::Shared(_) => {}
            AlgebraicFieldResult::Imported(_) => {
                self.bind_native_field(name, &value.clone().into_native())
            }
        }
    }

    pub(super) fn bind_native_field(&mut self, name: &BindingName, value: &AlgebraicValue) {
        match value {
            AlgebraicValue::Program(value) => {
                bind_value(
                    name,
                    value.clone().into(),
                    &mut self.state,
                    &mut self.values,
                );
            }
            // A constructor field that is itself an enum can be the
            // scrutinee of another match or the program value returned
            // by this arm. Use the same lexical binding as for a
            // retained field, for written and generated names alike.
            AlgebraicValue::Algebraic(value) if !value.algebraic_type.is_rigid() => {
                self.values.insert(
                    name.clone(),
                    KernelTermImport::for_exact_field_inputs().algebraic(value),
                );
            }
            AlgebraicValue::Algebraic(value) => {
                self.algebraic
                    .to_mut()
                    .insert(name.to_owned(), value.clone());
            }
            AlgebraicValue::Integer(_) => {}
        }
    }

    pub(super) fn bind_program_local(&mut self, name: &BindingName, value: SpecValue) {
        if matches!(name, BindingName::Generated(_)) {
            bind_value(name, value, &mut self.state, &mut self.values);
            return;
        }
        let ty = value.program_type();
        self.state.locals.set_retained_typed_with_all_qualifiers(
            name.to_owned(),
            value,
            ty,
            false,
            false,
            false,
            false,
        );
    }

    pub(super) fn as_scope(&self) -> SpecScope<'_> {
        SpecScope {
            state: &self.state,
            algebraic_bindings: &self.algebraic,
            values: Some(&self.values),
            loop_entry_state: self.loop_entry_state,
            fold_binders: Some(&self.fold_binders),
        }
    }
}

#[derive(Clone)]
struct Path {
    state: ExecutionState,
    values: Values,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    context: PureFactContext,
    mandatory_only: bool,
}

#[derive(Clone)]
struct ReturnBinding<'a> {
    name: &'a BindingName,
    body: &'a SpecExpression,
    state: ExecutionState,
    values: Values,
}

impl Path {
    fn bind(&mut self, name: &BindingName, value: SpecValue) {
        bind_value(name, value, &mut self.state, &mut self.values);
    }
    fn append(&mut self, path: &mut SpecExpressionPath, base: &PureFactContext) -> bool {
        let next_context =
            assumptions_with_path_context(&self.context, &path.facts, &path.obligations);
        let mandatory = !path.obligations.iter().any(ProofObligation::is_assumable);
        if self.facts.is_empty() && path.facts.is_empty() && self.mandatory_only && mandatory {
            // Arithmetic debts are mandatory output, not assumptions or path
            // selection. Move each new debt once instead of cloning the whole
            // growing prefix at every binding.
            self.obligations.append(&mut path.obligations);
        } else {
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &self.facts,
                &self.obligations,
                &path.facts,
                &path.obligations,
                base,
                &self.context,
            ) else {
                return false;
            };
            self.facts = facts;
            self.obligations = obligations;
        }
        self.mandatory_only &= mandatory;
        self.context = next_context;
        true
    }
}

/// Logical binders retain values without allocating C storage or pseudo-slots.
pub(super) fn bind_value(
    name: &BindingName,
    value: SpecValue,
    state: &mut ExecutionState,
    values: &mut Values,
) {
    match value {
        SpecValue::Shared(root) => values.insert(name.clone(), root),
        SpecValue::Native(value) if matches!(name, BindingName::Generated(_)) => values.insert(
            name.clone(),
            KernelTermImport::default().program_value(&value),
        ),
        SpecValue::Native(value) => {
            values.remove(name);
            state.locals.set(name.clone(), value);
        }
    }
}

pub(super) fn evaluate(
    scope: SpecScope<'_>,
    expression: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
    comparison_operand: bool,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let mut pending = vec![(
        expression,
        Path {
            state: scope.state.clone(),
            values: scope.values.cloned().unwrap_or_default(),
            facts: ExecutionFacts::new(),
            obligations: Vec::new(),
            context: assumptions.clone(),
            mandatory_only: true,
        },
        false,
        Vec::<ReturnBinding<'_>>::new(),
    )];
    let mut result = Vec::new();
    while let Some((expression, path, charge, mut continuation)) = pending.pop() {
        let local_scope = SpecScope {
            state: &path.state,
            values: Some(&path.values),
            ..scope
        };
        if let SpecExpression::Let { name, value, body } = expression {
            // The outer expression dispatcher charged the first let already.
            if charge {
                budget.consume_expression_step()?;
            }
            if matches!(value.as_ref(), SpecExpression::Let { .. }) {
                continuation.push(ReturnBinding {
                    name,
                    body,
                    state: path.state.clone(),
                    values: path.values.clone(),
                });
                pending.push((value, path, true, continuation));
                continue;
            }
            let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
                local_scope,
                value,
                &path.context,
                budget,
            )?;
            let mut paths = paths.into_iter().peekable();
            let mut prefix = Some((path, continuation));
            let start = pending.len();
            while let Some(mut value_path) = paths.next() {
                let (mut next, continuation) = if paths.peek().is_some() {
                    prefix.as_ref().unwrap().clone()
                } else {
                    prefix.take().unwrap()
                };
                if !next.append(&mut value_path, assumptions) {
                    continue;
                }
                next.bind(name, value_path.value);
                pending.push((body, next, true, continuation));
            }
            // The explicit work stack retains source path order.
            pending[start..].reverse();
        } else {
            let paths = evaluate_spec_result_in(
                local_scope,
                expression,
                &path.context,
                budget,
                comparison_operand && continuation.is_empty(),
            )?;
            let mut paths = paths.into_iter().peekable();
            let mut prefix = Some((path, continuation));
            let start = pending.len();
            while let Some(mut body) = paths.next() {
                let (mut completed, mut continuation) = if paths.peek().is_some() {
                    prefix.as_ref().unwrap().clone()
                } else {
                    prefix.take().unwrap()
                };
                if completed.append(&mut body, assumptions) {
                    if let Some(binding) = continuation.pop() {
                        completed.state = binding.state;
                        completed.values = binding.values;
                        completed.bind(binding.name, body.value);
                        pending.push((binding.body, completed, true, continuation));
                        continue;
                    }
                    result.push(SpecExpressionPath {
                        value: body.value,
                        facts: completed.facts,
                        obligations: completed.obligations,
                    });
                }
            }
            pending[start..].reverse();
        }
    }
    Ok(result)
}
