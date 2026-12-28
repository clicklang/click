//! Whether a generic theorem's statement can depend on the size of the type
//! its `T*` parameters point to.
//!
//! A generic theorem is proved once, with every `T*` stepping by a stand-in
//! width, so it is proved for the types of that width. It holds at another
//! width only when its statement means the same at every width. This accepts
//! the statements that plainly do: they compare pointers for equality, or say
//! how the element ranges of one pointer lie, with bounds that cannot wrap.

use std::collections::BTreeSet;

use super::*;
use crate::surface::validation::AnalysisInput;

/// The type parameters `T` a theorem has a `T*` parameter for. Its proof steps
/// only these pointers: a `T*` that some value holds, such as a datatype's
/// field, has no stride there.
pub(super) fn pointer_element_parameters(theorem: &TheoremDefinition) -> BTreeSet<String> {
    theorem
        .parameters()
        .iter()
        .filter_map(FunctionParameter::element_type_parameter)
        .collect()
}

/// Whether `theorem` states the same thing whatever its elements' size.
///
/// The walk visits the statement and, once each, the pure functions it calls.
pub(super) fn holds_at_every_element_size(
    theorem: &TheoremDefinition,
    functions: &ClickFunctionEnvironment,
) -> bool {
    if generics::reads_element_size(theorem) {
        return false;
    }
    let mut scan = SizeScan {
        functions,
        visited: BTreeSet::new(),
        range_base: None,
        narrow: theorem
            .parameters()
            .iter()
            .filter(|parameter| *parameter.click_type() == ClickType::Program(InterfaceType::Int32))
            .map(|parameter| parameter.name().to_string())
            .collect(),
    };
    let generic = generic_names(theorem.parameters());
    theorem.requires().iter().all(|requirement| {
        matches!(requirement, Requirement::Proposition(requirement)
            if scan.proposition(requirement, &generic))
    }) && theorem.ensures().iter().all(|ensure| {
        ensure.condition().is_none()
            && ensure.proof_bindings.is_empty()
            && matches!(ensure.ensure(), Ensure::Proposition(ensure)
                if scan.proposition(ensure, &generic))
    })
}

/// The parameters whose types mention a type parameter, as written.
fn generic_names(parameters: &[FunctionParameter]) -> BTreeSet<String> {
    parameters
        .iter()
        .filter(|parameter| {
            !matches!(
                parameter.click_type(),
                ClickType::Integer | ClickType::Proposition
            ) && !matches!(parameter.click_type(), ClickType::Program(ty) if ty.is_c_integer())
        })
        .map(|parameter| parameter.name().to_string())
        .collect()
}

struct SizeScan<'a> {
    functions: &'a ClickFunctionEnvironment,
    visited: BTreeSet<String>,
    /// The one pointer whose ranges the statement names.
    range_base: Option<String>,
    /// The `int32` parameters: 2^31 elements of any size do not wrap.
    narrow: BTreeSet<String>,
}

impl SizeScan<'_> {
    fn proposition(&mut self, proposition: &SyntaxProposition, generic: &BTreeSet<String>) -> bool {
        use SyntaxProposition as P;
        match proposition {
            P::And(left, right) | P::Or(left, right) | P::Implies(left, right) => {
                self.proposition(left, generic) && self.proposition(right, generic)
            }
            P::Not(body) => self.proposition(body, generic),
            P::Comparison {
                left,
                operator: ComparisonOperator::Equal | ComparisonOperator::NotEqual,
                right,
            } if self.value(left, generic) && self.value(right, generic) => true,
            P::Separate { left, right }
            | P::Contains {
                parent: left,
                child: right,
            } => self.ranges(left) && self.ranges(right),
            other => free_of_types(AnalysisInput::Proposition(other), generic),
        }
    }

    /// Whether the value is one of its operands' values unchanged, or does
    /// not involve a type parameter.
    fn value(&mut self, term: &SyntaxTerm, generic: &BTreeSet<String>) -> bool {
        match term {
            term if written_name(term).is_some() => true,
            SyntaxTerm::Call { name, arguments } => {
                arguments.iter().all(|value| self.value(value, generic)) && self.function(name)
            }
            other => free_of_types(AnalysisInput::Term(other), generic),
        }
    }

    fn function(&mut self, name: &str) -> bool {
        if self.visited.contains(name) {
            return true;
        }
        let functions = self.functions;
        let Some(definition) = functions.get(name) else {
            return false;
        };
        self.visited.insert(name.to_string());
        definition
            .body
            .as_ref()
            .is_some_and(|body| self.value(body, &generic_names(definition.parameters())))
    }

    /// Ranges of elements of one pointer, joined by `*`. Scaling every
    /// element scales them all, so how they lie does not change.
    fn ranges(&mut self, resource: &ResourceSubject) -> bool {
        let (base, start, end) = match resource {
            ResourceSubject::Star(left, right) => return self.ranges(left) && self.ranges(right),
            ResourceSubject::Emp => return true,
            ResourceSubject::Memory(segment) => match segment.surface_range() {
                Some((base, start, end)) => (base, start, Some(end)),
                None => return false,
            },
            ResourceSubject::SavedMemory { base, start, end } => (base, start, end.as_ref()),
            _ => return false,
        };
        let Some(base) = written_name(base) else {
            return false;
        };
        self.range_base.get_or_insert_with(|| base.to_string()) == base
            && self.narrow_bound(start)
            && end.is_none_or(|end| self.narrow_bound(end))
    }

    fn narrow_bound(&self, bound: &SyntaxTerm) -> bool {
        match bound {
            SyntaxTerm::IntegerLiteral(value) => value.parse::<i32>().is_ok(),
            bound => written_name(bound).is_some_and(|name| self.narrow.contains(name)),
        }
    }
}

fn written_name(term: &SyntaxTerm) -> Option<&str> {
    match term {
        SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => Some(name),
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => name.metadata_name(),
        _ => None,
    }
}

/// Whether `input` names no value of a generic type and writes no type
/// argument, so that no type parameter is involved.
fn free_of_types(input: AnalysisInput<'_>, generic: &BTreeSet<String>) -> bool {
    let mut names = BTreeSet::new();
    match input {
        AnalysisInput::Term(term) => collect_contract_expression_referenced_names(term, &mut names),
        AnalysisInput::Proposition(proposition) => {
            collect_click_proposition_referenced_names(proposition, &mut names)
        }
        AnalysisInput::Resource(_) => return false,
    }
    names.is_disjoint(generic) && writes_no_type(input)
}

fn writes_no_type(input: AnalysisInput<'_>) -> bool {
    let own = match input {
        AnalysisInput::Term(term) => {
            !matches!(term,
            SyntaxTerm::Call { arguments, .. } if !arguments.types.is_empty())
                && !matches!(
                    term,
                    SyntaxTerm::TypeValue(_)
                        | SyntaxTerm::TypeOf(_)
                        | SyntaxTerm::Lambda { .. }
                        | SyntaxTerm::AlgebraicConstructor { .. }
                )
        }
        AnalysisInput::Proposition(proposition) => match proposition {
            SyntaxProposition::PredicateCall { arguments, .. } => arguments.types.is_empty(),
            SyntaxProposition::ForAll { .. } | SyntaxProposition::Exists { .. } => false,
            _ => true,
        },
        AnalysisInput::Resource(_) => false,
    };
    own && !input.any_child(|child| !writes_no_type(child))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn holds(statement: &str) -> bool {
        let source = format!(
            "function same<T>(p: T*) -> T* {{ p }}\n\
             function next<T>(p: T*) -> uint64 {{ address(p + 1) }}\n\
             theorem t<T>(p: T*, q: T*, i: int32, n: uint64, r: Resource) {{ {statement} }}"
        );
        let file = crate::surface::parser::parse_library_file_items(&source)
            .unwrap_or_else(|error| panic!("{}\n{source}", error.report()));
        let functions = ClickFunctionEnvironment::new(file.click_function_definitions());
        holds_at_every_element_size(&file.theorem_definitions[0], &functions)
    }

    #[test]
    fn pointer_equalities_and_narrow_ranges_hold_at_every_element_size() {
        for statement in [
            "requires p == q; ensures q == p;",
            "requires p != q; ensures not (p == q);",
            "ensures same(p) == p;",
            "ensures same<T>(p) == same(q) implies p == q;",
            "requires 0 <= i; ensures contains(memory(p[0..i]), memory(p[1..3]));",
            "ensures separate(memory(p[0..1]) * memory(p[1..2]), memory(p[i..4]));",
        ] {
            assert!(holds(statement), "{statement}");
        }
    }

    #[test]
    fn statements_an_element_size_can_change_are_kept_to_the_proved_size() {
        for statement in [
            "ensures address(p + 1) == address(p) + 8u64;",
            "ensures sizeof(T) == 8u64;",
            "requires n + sizeof(T) == 8u64; ensures p == p;",
            "requires p + sizeof(T) == q; ensures p == q;",
            "requires (sizeof(T) as int32) == 8; ensures p == p;",
            "ensures &p[1] != p;",
            "ensures next(p) == n;",
            "ensures p[0] == p[0];",
            "requires aligned(p, 8); ensures aligned(p + 1, 8);",
            "requires viewable(p[0..n]); ensures n <= 1152921504606846975u64;",
            // The product of a 64-bit bound and the element size can wrap.
            "ensures contains(memory(p[0..n]), memory(p[0..1]));",
            "ensures contains(memory(p[0..2147483648]), memory(p[0..1]));",
            "ensures contains(memory(p[0..i]), memory(p[i]));",
            "ensures p + 1 == q + 1;",
            // How far apart two pointers lie is not a number of elements.
            "ensures separate(memory(p[0..1]), memory(q[0..1]));",
            "ensures contains(r, memory(p[0..1]));",
            "ensures separate(memory(p[0..1]), memory((p as (uint8 *))[8..9]));",
            "ensures forall (s: T*) { s == s };",
        ] {
            assert!(!holds(statement), "{statement}");
        }
    }
}
