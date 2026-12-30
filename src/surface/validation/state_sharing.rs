//! Whether a theorem's statement needs its arrays to share one memory.
//!
//! A theorem is proved for arrays of one memory. Applied to arrays of two
//! states, it still holds when an instance over one memory exists: copy each
//! array to a place of its own, with the contents its state gives it. No
//! clause can tell the copy apart unless it uses the array's address. An array
//! that is never read needs no copy, since its address is only a value. So the
//! arrays that a statement both reads and uses the address of must all be
//! arrays of one state.

use super::*;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct ArrayUse {
    read: bool,
    addressed: bool,
}

const READ: ArrayUse = ArrayUse {
    read: true,
    addressed: false,
};
const ADDRESSED: ArrayUse = ArrayUse {
    read: false,
    addressed: true,
};
const BOTH: ArrayUse = ArrayUse {
    read: true,
    addressed: true,
};

/// The uses of every name in a statement or a definition. A binder that
/// reuses a parameter's name adds its uses to the parameter's, which can only
/// ask for more sharing.
struct ArrayUses<'a> {
    definitions: SpecDefinitions<'a>,
    /// The uses each definition makes of its parameters, or `None` while its
    /// body is being read.
    parameters: BTreeMap<&'a str, Option<Vec<ArrayUse>>>,
    /// The definition whose body is being read, and the uses found so far.
    current: Option<(&'a str, Vec<ArrayUse>)>,
    names: BTreeMap<String, ArrayUse>,
}

/// The parameters of a theorem that its clauses both read and use the address
/// of.
pub(in crate::surface) fn arrays_read_and_addressed<'a>(
    clauses: impl Iterator<Item = &'a SyntaxProposition>,
    definitions: SpecDefinitions<'a>,
) -> BTreeSet<String> {
    let mut uses = ArrayUses {
        definitions,
        parameters: BTreeMap::new(),
        current: None,
        names: BTreeMap::new(),
    };
    for clause in clauses {
        uses.visit(AnalysisInput::Proposition(clause), ADDRESSED);
    }
    uses.names
        .into_iter()
        .filter_map(|(name, used)| (used == BOTH).then_some(name))
        .collect()
}

impl<'a> ArrayUses<'a> {
    fn note(&mut self, name: &str, used: ArrayUse) {
        let entry = self.names.entry(name.to_string()).or_default();
        entry.read |= used.read;
        entry.addressed |= used.addressed;
    }

    fn visit_program_expression(&mut self, expression: &ProgramExpression, used: ArrayUse) {
        use ProgramExpression as E;
        let through = if used == ADDRESSED { ADDRESSED } else { BOTH };
        let load = if used.read { BOTH } else { READ };
        match expression {
            E::Variable(name) => {
                if let Some(name) = name.named() {
                    self.note(name, used);
                }
            }
            E::Load(pointer) | E::TypedLoad { pointer, .. } => {
                self.visit_program_expression(pointer, load);
            }
            E::Cast {
                expression: pointer,
                ..
            }
            | E::PointerOffsetBytes { pointer, .. }
            | E::Subobject { pointer, .. } => self.visit_program_expression(pointer, used),
            E::Add(base, offset) | E::Subtract(base, offset) => {
                self.visit_program_expression(base, used);
                self.visit_program_expression(offset, through);
            }
            E::Multiply(..) | E::Value(_) => {
                crate::kernel::program_expression::for_each_child(expression, |child| {
                    self.visit_program_expression(child, through);
                });
            }
            _ => crate::kernel::program_expression::for_each_child(expression, |child| {
                self.visit_program_expression(child, BOTH);
            }),
        }
    }

    fn visit_segment(&mut self, segment: &ContractSegment, base: ArrayUse) {
        self.visit_program_expression(&segment.base, base);
        self.visit_program_expression(&segment.start, BOTH);
        self.visit_program_expression(&segment.end, BOTH);
    }

    /// Records how `input` uses each array name in it. `used` is how the
    /// value of `input` itself is used.
    fn visit(&mut self, input: AnalysisInput<'a>, used: ArrayUse) {
        use AnalysisInput::{Proposition, Resource, Term};
        crate::instrumentation::record_deterministic_work(1);
        // A pointer that is only read through keeps that use along these
        // forms. Anything else that computes a pointer uses its address too.
        let through = if used == ADDRESSED { ADDRESSED } else { BOTH };
        // A copy keeps the addresses stored in it, and not what they point
        // to. An array whose stored pointer is read through stays in place.
        let load = if used.read { BOTH } else { READ };
        match input {
            Term(SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name)) => {
                self.note(name, used);
            }
            Term(SyntaxTerm::Add(base, offset) | SyntaxTerm::Subtract(base, offset)) => {
                self.visit(Term(base), used);
                self.visit(Term(offset), through);
            }
            Term(SyntaxTerm::Index(base, index)) => {
                self.visit(Term(base), load);
                self.visit(Term(index), ADDRESSED);
            }
            Term(SyntaxTerm::ArrayIndex { base, indexes, .. }) => {
                self.visit(Term(base), load);
                for index in indexes {
                    self.visit(Term(index), ADDRESSED);
                }
            }
            Term(SyntaxTerm::MemoryLoad { pointer: base, .. } | SyntaxTerm::Field { base, .. }) => {
                self.visit(Term(base), load);
            }
            Term(SyntaxTerm::CUnary { operand, op }) => match op {
                CUnaryOp::Load | CUnaryOp::TypedLoad(_) => self.visit(Term(operand), load),
                CUnaryOp::Cast(_)
                | CUnaryOp::PointerOffsetBytes(_)
                | CUnaryOp::Subobject { .. } => self.visit(Term(operand), used),
                CUnaryOp::AddressOf { .. } => {
                    input.for_each_child(|child| self.visit_all(child));
                }
                _ => self.visit(Term(operand), through),
            },
            // The name bound to an array reads it as well as holding it.
            Term(SyntaxTerm::Let { value, body, .. }) => {
                self.visit_all(Term(value));
                self.visit(Term(body), used);
            }
            Term(SyntaxTerm::Call { name, arguments }) => {
                let name = generic_instance_source_name(name);
                match name {
                    crate::surface::RUST_SLICE_LEN | crate::surface::RUST_STR_LEN => {}
                    // A snapshot observes the fragments stored in the array.
                    // The address of the storage is not one of those fragments.
                    crate::kernel::REPRESENTATION_FUNCTION_NAME => {
                        if let [array, lo, hi] = &arguments[..] {
                            self.visit(Term(array), READ);
                            self.visit(Term(lo), ADDRESSED);
                            self.visit(Term(hi), ADDRESSED);
                        }
                    }
                    "to_integer" => {
                        for argument in arguments {
                            self.visit(Term(argument), ADDRESSED);
                        }
                    }
                    crate::surface::RUST_SLICE_AS_PTR | crate::surface::RUST_STR_AS_PTR => {
                        for argument in arguments {
                            self.visit(Term(argument), used);
                        }
                    }
                    _ => {
                        let definition = self.definitions.functions.get(name);
                        self.visit_call(
                            definition.and_then(|definition| {
                                Some((
                                    definition.name(),
                                    definition.parameters(),
                                    Term(definition.body()?),
                                ))
                            }),
                            arguments,
                        );
                    }
                }
            }
            Proposition(SyntaxProposition::PredicateCall { name, arguments }) => {
                let name =
                    predicate_declaration_name(&self.definitions.predicates.definitions, name);
                let definition = self.definitions.predicates.get(name);
                self.visit_call(
                    definition.and_then(|definition| {
                        Some((
                            definition.name(),
                            definition.parameters(),
                            Proposition(definition.body()?),
                        ))
                    }),
                    arguments,
                );
            }
            Term(
                SyntaxTerm::Apply { .. }
                | SyntaxTerm::MethodCall { .. }
                | SyntaxTerm::AlgebraicConstructor { .. }
                | SyntaxTerm::SequenceLiteral(_),
            ) => {
                input.for_each_child(|child| self.visit_all(child));
            }
            Term(SyntaxTerm::ProgramExpression(expression)) => {
                self.visit_program_expression(expression, used);
            }
            // Whether an array can be read is a fact about its contents'
            // place, which a copy has too.
            Proposition(
                SyntaxProposition::Loadable { segment }
                | SyntaxProposition::ResourceViewable {
                    resource: ResourceSubject::Memory(segment),
                },
            ) => self.visit_segment(segment, READ),
            Resource(ResourceSubject::Memory(segment)) => self.visit_segment(segment, BOTH),
            Resource(ResourceSubject::Star(left, right)) => {
                self.visit(Resource(left), used);
                self.visit(Resource(right), used);
            }
            _ => input.for_each_child(|child| self.visit(child, through)),
        }
    }

    /// Takes every name in `input` to be both read and addressed.
    fn visit_all(&mut self, input: AnalysisInput<'a>) {
        self.visit(input, BOTH);
    }

    fn visit_call(
        &mut self,
        definition: Option<(&'a str, &'a [FunctionParameter], AnalysisInput<'a>)>,
        arguments: &'a [SyntaxTerm],
    ) {
        let uses = definition.and_then(|(name, parameters, body)| match &self.current {
            Some((current, uses)) if *current == name => Some(uses.clone()),
            _ => self.parameter_uses(name, parameters, body),
        });
        for (index, argument) in arguments.iter().enumerate() {
            let used = match &uses {
                Some(uses) => uses.get(index).copied().unwrap_or(BOTH),
                None => BOTH,
            };
            self.visit(AnalysisInput::Term(argument), used);
        }
    }

    /// The uses a definition makes of its parameters, or `None` inside a
    /// cycle of several definitions.
    fn parameter_uses(
        &mut self,
        name: &'a str,
        parameters: &'a [FunctionParameter],
        body: AnalysisInput<'a>,
    ) -> Option<Vec<ArrayUse>> {
        if let Some(uses) = self.parameters.get(name) {
            return uses.clone();
        }
        self.parameters.insert(name, None);
        let names = std::mem::take(&mut self.names);
        let outer = self.current.take();
        let mut uses = vec![ArrayUse::default(); parameters.len()];
        // Each pass adds a use, so a recursive definition is read at most
        // twice for each parameter.
        loop {
            self.current = Some((name, uses.clone()));
            self.visit(body, ADDRESSED);
            let found = std::mem::take(&mut self.names);
            // A read through a name bound inside may reach any array whose
            // address the body uses.
            let reads_a_binder = found.iter().any(|(name, used)| {
                used.read && !parameters.iter().any(|parameter| parameter.name() == name)
            });
            let next = parameters
                .iter()
                .map(|parameter| {
                    let mut used = found.get(parameter.name()).copied().unwrap_or_default();
                    used.read |= used.addressed && reads_a_binder;
                    used
                })
                .collect::<Vec<_>>();
            if next == uses {
                break;
            }
            uses = next;
        }
        self.current = outer;
        self.names = names;
        self.parameters.insert(name, Some(uses.clone()));
        Some(uses)
    }
}
