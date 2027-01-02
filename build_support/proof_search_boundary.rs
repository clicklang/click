//! Exact migration inventory for proof-operation dependencies on discovery.
//! This is a source boundary, not a Rust complexity proof. Candidate-state
//! access and inline loops still require the operation audit.
use super::test_only;
use std::collections::BTreeMap;
use syn::visit::Visit;

pub const MANIFEST: &str = include_str!("proof_search_edges.tsv");
const NORMALIZE_EXPANSION_MANIFEST: &str = include_str!("normalize_expansion_edges.tsv");
pub const OWNERSHIP_FALLBACK_MANIFEST: &str = include_str!("ownership_fallback_edges.tsv");
const DRIVER_METHODS: &str = include_str!("proof_driver_methods.txt");
pub const OWNERSHIP_FALLBACK_TARGETS: &str = include_str!("ownership_fallback_targets.txt");
pub const TARGETS: &str = include_str!("proof_search_targets.txt");

/// Keep the retired schedulers out of proof operations without
/// authorizing their reintroduction on ProofDriver.
pub fn is_driver_method(name: &str) -> bool {
    DRIVER_METHODS.lines().any(|method| method == name)
        || matches!(
            name,
            "apply_execution_steps_within"
                | "apply_execution_if_within"
                | "apply_execution_branch_within"
                | "apply_focused_expanded_execution_arm"
                | "apply_expanded_execution_if"
        )
}

fn is_normalize_expansion_target(target: &str) -> bool {
    matches!(
        target,
        "Normalize"
            | "NormalizeUsing"
            | "CompatibilityNormalize"
            | "apply_normalization_closure"
            | "apply_normalize"
            | "apply_normalize_using"
            | "try_normalize_after_arithmetic_bounds"
    )
}

// ProofSearch methods sometimes live next to operations. These planner
// modules also have free functions and local types that do discovery.
fn search_module(path: &str) -> bool {
    path == "src/surface/planning.rs"
        || path.starts_with("src/surface/planning/")
        || path.strip_prefix("src/surface/proof/").is_some_and(|name| {
            matches!(
                name.split(['/', '.']).next(),
                Some(
                    "smart_closures"
                        | "smart_execution"
                        | "selected_arithmetic"
                        | "signed_definedness"
                        | "wide_arithmetic"
                        | "guarded_consequents"
                        | "execution_planning"
                )
            )
        })
}

// The driver reads written instructions. Search consumes the selected
// proposition, including when it splits a condition or rewrites a goal.
// Expansion may still construct the corresponding written instruction.
fn is_search_lowering_target(target: &str) -> bool {
    target.starts_with("apply_step(")
        || target.starts_with("lower_fixed_state_proposition")
        || target.starts_with("lower_pure_theorem_proposition")
        || target.starts_with("lower_stated_proposition")
        || target.starts_with("lower_resource_clause")
        || matches!(
            target,
            "driver.try_deduce"
                | "select_deduction"
                | "SelectedPremises::Written"
                | "lower_surface_proposition"
                | "lower_integer_surface_proposition"
                | "lower_cited_surface_proposition"
                | "lower_surface_goal"
                | "lower_surface_goal_recording_introductions"
                | "lower_rewrite_equality"
                | "read_rewrite"
                | "apply_claim_rewrite"
                | "read_execution_clause"
                | "elaborate_proof_clause"
                | "split_focused_if"
                | "split_focused_execution_if"
                | "lower_conjunct_label"
                | "lower_proposition_in_mode"
                | "lower_at_execution_frontier"
                | "lower_named_formula"
                // A script submitted for checking reads its written
                // premises too, even when a helper constructed the steps.
                | "try_generated_linear_script"
                | "try_addressed_linear_script"
                | "run_addressed_linear_script"
                | "run_linear_script"
                | "try_authoritative_linear_script"
                | "try_authoritative_linear_script_reporting"
                | "try_authoritative_linear_script_leaving_open"
                | "apply_ordinary_transport_steps"
                | "apply_have_step"
                | "apply_named_have_step"
                | "lower_proposition_spelling"
                | "lower_proposition_spelling_owing"
                | "surface_lowers_to"
                | "goal_lowers_from"
                | "cite_premise"
                | "cite_premises"
                | "open_have"
                | "open_have_as_written"
                | "open_source_have"
                | "begin_have"
        )
}

// Constructing written steps for expansion is fine. Search can only
// submit primitive instructions with no written arguments. A driver
// may also dispatch the caller's script, but cannot manufacture a
// written instruction and immediately submit it for checking.
#[derive(Clone, Copy)]
enum SubmittedStep {
    Primitive,
    Written(&'static str),
}

fn submitted_step(step: &syn::Expr) -> Option<SubmittedStep> {
    let path = match step {
        syn::Expr::Call(call) => {
            let syn::Expr::Path(path) = call.func.as_ref() else {
                return None;
            };
            &path.path
        }
        syn::Expr::Struct(step) => &step.path,
        syn::Expr::Path(path) => &path.path,
        syn::Expr::Paren(group) => return submitted_step(&group.expr),
        syn::Expr::Group(group) => return submitted_step(&group.expr),
        _ => return None,
    };
    let kind = match path.segments.last()?.ident.to_string().as_str() {
        "CloseByFact" | "Step" | "Intro" | "Enumerate"
            if path
                .segments
                .iter()
                .rev()
                .nth(1)
                .is_some_and(|s| s.ident == "ProofStep") =>
        {
            return Some(SubmittedStep::Primitive);
        }
        "Both" => Some("apply_step(Both)"),
        "Witness" => Some("apply_step(Witness)"),
        "UnfoldResource" | "UnfoldWitnesses" => Some("apply_step(UnfoldResource)"),
        "ObserveResource" | "ObserveSubject" => Some("apply_step(Observe)"),
        "ApplyTheorem" => Some("apply_step(ApplyTheorem)"),
        "have" | "have_applied" | "Have" => Some("apply_step(Have)"),
        "Reveal" => Some("apply_step(Reveal)"),
        "LetSatisfy" => Some("apply_step(LetSatisfy)"),
        "Instantiate" => Some("apply_step(Instantiate)"),
        "CheckUintn" => Some("apply_step(CheckUintn)"),
        "If" => Some("apply_step(If)"),
        "Cases" => Some("apply_step(Cases)"),
        "Rewrite" => Some("apply_step(Rewrite)"),
        "ApplyFact" | "ApplyFactUsing" => Some("apply_step(ApplyFact)"),
        "ApplyPlannedTheorem" | "integer_application" => Some("apply_step(ApplyPlannedTheorem)"),
        "ArithmeticUsing" => Some("apply_step(ArithmeticUsing)"),
        _ => None,
    };
    kind.map(SubmittedStep::Written)
}

#[derive(Default)]
struct Inventory {
    search_module: bool,
    function: String,
    owner: String,
    // Direct constructors assigned to simple locals in the current block.
    local_steps: Vec<(String, Option<SubmittedStep>)>,
    edges: BTreeMap<(String, String, String), usize>,
    errors: Vec<String>,
}
impl Inventory {
    fn checks_submissions(&self) -> bool {
        self.search_module || matches!(self.owner.as_str(), "ProofSearch" | "ProofDriver")
    }

    fn step_kind(&self, step: &syn::Expr) -> Option<SubmittedStep> {
        match step {
            syn::Expr::Path(path) if path.path.get_ident().is_some() => {
                let id = path.path.get_ident()?;
                self.local_steps
                    .iter()
                    .rev()
                    .find(|(name, _)| id == name)?
                    .1
            }
            syn::Expr::MethodCall(call) if call.method == "clone" && call.args.is_empty() => {
                self.step_kind(&call.receiver)
            }
            _ => submitted_step(step),
        }
    }

    fn submission(&mut self, method: &syn::Ident, step: Option<&syn::Expr>) {
        if !self.checks_submissions() {
            return;
        }
        let method = method.to_string();
        if !matches!(
            method.as_str(),
            "apply" | "apply_step" | "apply_step_then_close"
        ) {
            return;
        }
        let target = match step.and_then(|expr| self.step_kind(expr)) {
            Some(SubmittedStep::Primitive) => return,
            Some(SubmittedStep::Written(target)) => target,
            // A helper result is opaque. Require a typed operation even
            // when the constructor is hidden in another function.
            None if method != "apply" && (self.search_module || self.owner == "ProofSearch") => {
                "apply_step(unclassified)"
            }
            None => return,
        };
        *self
            .edges
            .entry((self.owner.clone(), self.function.clone(), target.to_owned()))
            .or_default() += 1;
    }

    fn record(&mut self, target: &str) {
        if (self.search_module || self.owner == "ProofSearch") && is_search_lowering_target(target)
            // A generated script is always planner output, including
            // one submitted by a helper outside a search module.
            || target == "try_generated_linear_script"
            || is_normalize_expansion_target(target)
            || TARGETS
                .lines()
                .chain(OWNERSHIP_FALLBACK_TARGETS.lines())
                .any(|name| name == target)
        {
            *self
                .edges
                .entry((self.owner.clone(), self.function.clone(), target.to_owned()))
                .or_default() += 1;
        }
    }
    fn tokens(&mut self, tokens: proc_macro2::TokenStream) {
        for token in tokens {
            match token {
                proc_macro2::TokenTree::Ident(id) => self.record(&id.to_string()),
                proc_macro2::TokenTree::Group(group) => self.tokens(group.stream()),
                _ => (),
            }
        }
    }
}
impl<'ast> Visit<'ast> for Inventory {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        let attrs = match item {
            syn::Item::Fn(i) => &i.attrs,
            syn::Item::Impl(i) => &i.attrs,
            syn::Item::Mod(i) => &i.attrs,
            syn::Item::Use(i) => &i.attrs,
            _ => return syn::visit::visit_item(self, item),
        };
        if !test_only(attrs) {
            syn::visit::visit_item(self, item);
        }
    }
    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        let previous = self.owner.clone();
        self.owner = match item.self_ty.as_ref() {
            syn::Type::Path(p) => p.path.segments.last().unwrap().ident.to_string(),
            _ => "impl".into(),
        };
        for i in &item.items {
            self.visit_impl_item(i);
        }
        self.owner = previous;
    }
    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        if test_only(&item.attrs) {
            return;
        }
        let name = item.sig.ident.to_string();
        if self.owner == "ProofDriver" && !DRIVER_METHODS.lines().any(|n| n == name) {
            self.errors
                .push(format!("unclassified ProofDriver entry point: {name}"));
        }
        if matches!(self.owner.as_str(), "Proof" | "ProofScope" | "ProofObject")
            && is_driver_method(&name)
        {
            self.errors.push(format!(
                "driver method must not return to {}: {name}",
                self.owner
            ));
        }
        if (self.owner == "ResourceContext" && name == "admit_without_discovery")
            || (self.owner == "ProofScope" && name == "join")
            || (self.owner == "ProofObject" && name == "focus_contract_claim")
            || self.owner == "Proof"
                && matches!(
                    name.as_str(),
                    "check_theorem_with_selected_premises"
                        | "prepare_theorem_application"
                        | "finish_prepared_theorem_application"
                        | "finish_prepared_step"
                        | "begin_contract_claim"
                        | "begin_have"
                )
        {
            let guarded = matches!(item.block.stmts.first(), Some(syn::Stmt::Local(local))
                if test_only(&local.attrs)
                && matches!(&local.pat, syn::Pat::Ident(_))
                && local.init.as_ref().is_some_and(|init| matches!(init.expr.as_ref(),
                    syn::Expr::Call(call)
                    if matches!(call.func.as_ref(), syn::Expr::Path(path)
                        if path.path.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>()
                            == ["crate", "kernel", "search", "FastOperationScope", "enter"])
                    && matches!(call.args.first(), Some(syn::Expr::Lit(lit))
                        if matches!(&lit.lit, syn::Lit::Str(value) if value.value() == name)))));
            if !guarded {
                self.errors.push(format!(
                    "migrated operation must enter its no-discovery scope: {name}"
                ));
            }
        }
        if self.owner == "ProofSearch" {
            let guarded = matches!(item.block.stmts.first(), Some(syn::Stmt::Expr(
                syn::Expr::Call(call), Some(_)
            )) if matches!(call.func.as_ref(), syn::Expr::Path(path)
                if path.path.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>()
                    == ["crate", "kernel", "search", "record_discovery"])
                && test_only(&call.attrs)
                && matches!(call.args.first(), Some(syn::Expr::Lit(lit))
                    if matches!(&lit.lit, syn::Lit::Str(value) if value.value() == name)));
            if !guarded {
                self.errors.push(format!(
                    "ProofSearch entry must record discovery before doing work: {name}"
                ));
            }
        }
        if self.owner == "ProofSearch" && !TARGETS.lines().any(|n| n == name) {
            self.errors
                .push(format!("unclassified ProofSearch entry point: {name}"));
        }
        if matches!(self.owner.as_str(), "Proof" | "ProofObject")
            && TARGETS.lines().any(|n| n == name)
        {
            self.errors.push(format!(
                "search method must not return to {}: {name}",
                self.owner
            ));
        }
        let previous = self.function.clone();
        self.function = name;
        self.visit_block(&item.block);
        self.function = previous;
    }
    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        if test_only(&item.attrs) {
            return;
        }
        let previous = self.function.clone();
        self.function = if previous.is_empty() {
            item.sig.ident.to_string()
        } else {
            format!("{previous}/{}", item.sig.ident)
        };
        self.visit_block(&item.block);
        self.function = previous;
    }
    fn visit_block(&mut self, block: &'ast syn::Block) {
        if !self.checks_submissions() {
            return syn::visit::visit_block(self, block);
        }
        let before = self.local_steps.len();
        for stmt in &block.stmts {
            self.visit_stmt(stmt);
            if let syn::Stmt::Local(local) = stmt
                && let syn::Pat::Ident(name) = &local.pat
            {
                let kind = local
                    .init
                    .as_ref()
                    .and_then(|init| self.step_kind(&init.expr));
                if kind.is_some() || !self.local_steps.is_empty() {
                    self.local_steps.push((name.ident.to_string(), kind));
                }
            }
        }
        self.local_steps.truncate(before);
    }
    fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
        // ProofSearch::try_deduce takes selected evidence. The driver's
        // method accepts written premises and elaborates them first.
        if call.method == "try_deduce" {
            self.record("driver.try_deduce");
        }
        self.submission(&call.method, call.args.first());
        self.record(&call.method.to_string());
        syn::visit::visit_expr_method_call(self, call);
    }
    fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
        if let syn::Expr::Path(function) = call.func.as_ref()
            && let Some(segment) = function.path.segments.last()
        {
            if let Some(owner) = function.path.segments.iter().rev().nth(1) {
                if owner.ident == "ProofDriver" && segment.ident == "try_deduce" {
                    self.record("driver.try_deduce");
                }
                if owner.ident == "SelectedPremises" && segment.ident == "Written" {
                    self.record("SelectedPremises::Written");
                }
            }
            self.submission(&segment.ident, call.args.iter().nth(1));
        }
        syn::visit::visit_expr_call(self, call);
    }
    fn visit_expr_path(&mut self, expr: &'ast syn::ExprPath) {
        if let Some(last) = expr.path.segments.last() {
            // Local closures named `proves` and compiler-driver variables
            // named `driver` are not proof/search interface acquisitions.
            if expr.path.segments.len() != 1 || (last.ident != "proves" && last.ident != "driver") {
                self.record(&last.ident.to_string());
            }
        }
        syn::visit::visit_expr_path(self, expr);
    }
    fn visit_use_name(&mut self, name: &'ast syn::UseName) {
        self.record(&name.ident.to_string());
    }
    fn visit_use_rename(&mut self, name: &'ast syn::UseRename) {
        self.record(&name.ident.to_string());
    }
    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        self.tokens(mac.tokens.clone());
    }
    fn visit_attribute(&mut self, _: &'ast syn::Attribute) {}
}

pub fn inventory(path: &str, file: &syn::File) -> BTreeMap<String, usize> {
    let mut visitor = Inventory {
        search_module: search_module(path),
        ..Inventory::default()
    };
    visitor.visit_file(file);
    visitor
        .edges
        .into_iter()
        .map(|((owner, caller, target), count)| {
            // Reviewed roles describe callers, not a transitive complexity proof.
            let role = if is_search_lowering_target(&target) {
                "search-lowering"
            } else if caller.is_empty() {
                "import"
            } else if owner == "ProofDriver"
                && caller == "apply_step_without_outcome_wrapping"
                && target == "apply_cited_arithmetic"
            {
                // ArithmeticUsing is a smart step, not a certificate checker.
                // This one dispatch is distinct from arbitrary operation search.
                "driver"
            } else if owner == "ProofDriver"
                && target != "driver"
                && matches!(
                    caller.as_str(),
                    "apply_step_without_outcome_wrapping" | "apply_theorem_application"
                )
            {
                // Moving explicit tactic dispatch must not relabel its search
                // dependencies as legitimate implicit closing.
                "operation"
            } else if owner == "ProofDriver" || path.starts_with("src/surface/proof/driver/") {
                "driver"
            } else if owner == "ProofSearch"
                || path.starts_with("src/kernel/search")
                || path.starts_with("src/surface/planning/")
            {
                "search"
            } else if path.starts_with("src/kernel/") {
                if matches!(
                    target.as_str(),
                    "borrow_aliases"
                        | "borrow_access"
                        | "ownership_validity_candidates"
                        | "ownership_overlap"
                        | "owned_anchor_distinctness"
                        | "composition_context"
                ) {
                    "legacy-bridge"
                } else {
                    "legacy-caller"
                }
            } else if target == "driver" && matches!(owner.as_str(), "Proof" | "ProofScope") {
                "operation-to-driver"
            } else if owner == "ProofScope" {
                "scope-adapter"
            } else if matches!(
                caller.as_str(),
                "spelled_goal"
                    | "structural_proposition_candidate"
                    | "record_raise_lower_census"
                    | "trace_pointer_pair"
                    | "spell_refutation"
                    | "spelled_goal_for_search"
                    | "unsigned_surface_fact"
            ) {
                "presentation"
            } else if matches!(
                caller.as_str(),
                "apply_step_without_outcome_wrapping"
                    | "apply_theorem_application"
                    | "certified_transitions_from_execution"
                    | "capture_resource_field_initializer"
                    | "surface_branch_path_for_outcome"
                    | "symbolic_segment_covers"
            ) {
                "operation"
            } else if matches!(
                caller.as_str(),
                "apply_frontier_source_tactic"
                    | "run_linear_script"
                    | "solve_nested_have"
                    | "close_post_execution_claims_with_solve"
                    | "close_bundle_member_by_solve"
                    | "preservation_smart_step"
            ) {
                "dispatch"
            } else {
                // Mixed drivers and auxiliary planners need caller-level audit.
                "mixed"
            };
            (
                format!("{path}\t{role}\t{owner}::{caller}\t{target}"),
                count,
            )
        })
        .collect()
}

pub fn expected() -> BTreeMap<String, usize> {
    MANIFEST
        .lines()
        .chain(OWNERSHIP_FALLBACK_MANIFEST.lines())
        // Legacy normalization has its own ratchet in required CI. A
        // general proof-search allowance cannot authorize these references.
        .filter(|line| {
            !line
                .rsplit('\t')
                .nth(1)
                .is_some_and(is_normalize_expansion_target)
        })
        .chain(NORMALIZE_EXPANSION_MANIFEST.lines())
        // A reviewed search or expansion dependency cannot authorize
        // interpreting a generated spelling as proof input.
        .filter(|line| !line.contains("\tsearch-lowering\t"))
        .filter(|line| !line.starts_with('#') && !line.is_empty())
        .map(|line| {
            let (key, count) = line.rsplit_once('\t').expect("dependency record count");
            (
                key.to_owned(),
                count.parse().expect("dependency reference count"),
            )
        })
        .collect()
}

pub fn check(path: &str, file: &syn::File) -> Result<(), Vec<String>> {
    let expected = expected();
    let mut definitions = Inventory::default();
    definitions.visit_file(file);
    let mut errors = definitions.errors;
    let actual = inventory(path, file);
    for (key, count) in &actual {
        if expected.get(key).copied().unwrap_or(0) != *count {
            let target = key.rsplit_once('\t').expect("dependency inventory key").1;
            if is_search_lowering_target(target) {
                errors.push(format!(
                    "new or changed lowering in search: {key} ({count} references); elaborate written input in the driver and pass typed propositions into search"
                ));
            } else if is_normalize_expansion_target(target) {
                errors.push(format!(
                    "new or changed legacy normalization reference: {key} ({count} references); expand through checked proof steps"
                ));
            } else {
                errors.push(format!("unreviewed proof-search dependency: {key} ({count} references); preserve the frozen inventory or explicitly review this boundary change"));
            }
        }
    }
    for key in expected.keys() {
        if key.split('\t').next() == Some(path) && !actual.contains_key(key) {
            errors.push(format!("stale proof-search dependency: {key}; remove the reviewed record when deleting or relocating this edge"));
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}
