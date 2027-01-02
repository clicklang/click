//! Bounded scalar-pointer translation through named laws and exact index proofs.
//! Pointer domains come from a selected pointer relation, never address words.
use super::*;
use crate::kernel::proof::arithmetic_special::translated_scalar_pointer;
use crate::kernel::{KernelTerm, Pointer, StoredMachineTerm};
use SyntaxTerm as E;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Index {
    Signed,
    Unsigned,
}
impl Index {
    fn name(self) -> &'static str {
        match self {
            Self::Signed => "int32",
            Self::Unsigned => "uint64",
        }
    }
    fn format(self) -> MachineIntegerType {
        match self {
            Self::Signed => MachineIntegerType::Int32,
            Self::Unsigned => MachineIntegerType::UInt64,
        }
    }
    fn literal(self, value: u32) -> Offset {
        Offset {
            word: StoredMachineTerm::new(
                self.format(),
                KernelTerm::written_machine_literal(self.format(), u128::from(value)),
            ),
            spelling: E::ProgramExpression(ProgramExpression::value(match self {
                Self::Signed => int32(value),
                Self::Unsigned => crate::kernel::ProgramValue::uint64_literal(u64::from(value)),
            })),
            kind: self,
        }
    }
}

/// One written index with the word used by both the offset and its
/// arithmetic proof. Only a nonnegative literal can change carrier.
#[derive(Clone)]
struct Offset {
    word: StoredMachineTerm,
    spelling: E,
    kind: Index,
}

impl Offset {
    fn capture(input: &Proof<'_>, spelling: E) -> Option<Self> {
        let value = input.capture_program_argument(&spelling).ok()?;
        let kind = match value.program_type() {
            ProgramType::Int32 => Index::Signed,
            ProgramType::UInt64 => Index::Unsigned,
            _ => return None,
        };
        let word = StoredMachineTerm::from_value(value.value().clone())?;
        Some(Self {
            word,
            spelling,
            kind,
        })
    }

    fn signed_literal(&self) -> Option<u32> {
        if self.kind != Index::Signed {
            return None;
        }
        self.word
            .operand_view()
            .written_input_view()
            .word32_constant()
    }

    fn at_width(&self, kind: Index) -> Option<Self> {
        if kind == self.kind {
            return Some(self.clone());
        }
        let n = self.signed_literal()?;
        ((n as i32) >= 0).then(|| kind.literal(n))
    }

    fn observed(&self) -> Option<Operand> {
        Operand::observe(self.word.operand_view(), self.kind.format(), &self.spelling)
    }

    fn sum(&self, other: &Self) -> Self {
        let format = self.kind.format();
        let root = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Add,
            [
                self.word.operand_view().root().clone(),
                other.word.operand_view().root().clone(),
            ],
        );
        Self {
            word: StoredMachineTerm::new(format, root),
            spelling: add(self.spelling.clone(), other.spelling.clone()),
            kind: self.kind,
        }
    }
}

#[derive(Clone)]
struct PointerOperand {
    pointer: Pointer,
    spelling: E,
}

impl PointerOperand {
    fn offset(&self, index: &Offset) -> Option<Self> {
        Some(Self {
            pointer: translated_scalar_pointer(&self.pointer, &index.word)?,
            spelling: add(self.spelling.clone(), index.spelling.clone()),
        })
    }

    fn equal_to(&self, other: &Self) -> CitedPremise {
        CitedPremise {
            kernel: Proposition::condition_is(
                StoredConditionTerm::logical_pointer_equal(&self.pointer, &other.pointer),
                true,
            ),
            spelling: equality(self.spelling.clone(), other.spelling.clone()),
        }
    }
}

fn add(a: E, b: E) -> E {
    E::Add(Box::new(a), Box::new(b))
}
fn equality(a: E, b: E) -> SyntaxProposition {
    SyntaxProposition::Comparison {
        left: a,
        operator: ComparisonOperator::Equal,
        right: b,
    }
}
#[derive(Clone)]
struct Chain {
    original: PointerOperand,
    base: PointerOperand,
    indices: Vec<Offset>,
}

fn capture_pointer(input: &Proof<'_>, expression: &E) -> Option<Pointer> {
    input
        .capture_program_argument(expression)
        .ok()?
        .pointer()
        .cloned()
}

fn chain(input: &Proof<'_>, expression: &E, original: Pointer) -> Option<Chain> {
    let pointee = pointee_name(&original)?;
    let same_pointee =
        |inner: &E| capture_pointer(input, inner).and_then(|p| pointee_name(&p)) == Some(pointee);
    let mut base = expression.clone();
    let mut indices = Vec::new();
    let mut steps = 0usize;
    loop {
        if steps >= 64 || crate::instrumentation::deadline_exceeded_with_work(1) {
            return None;
        }
        steps += 1;
        match base {
            E::CUnary {
                op: CUnaryOp::Cast(_),
                ref operand,
            } if same_pointee(operand) => {
                let E::CUnary { operand, .. } = base else {
                    unreachable!();
                };
                base = *operand;
            }
            E::ProgramExpression(ProgramExpression::Cast {
                expression: ref operand,
                ..
            }) if same_pointee(&E::ProgramExpression((**operand).clone())) => {
                let E::ProgramExpression(ProgramExpression::Cast { expression, .. }) = base else {
                    unreachable!();
                };
                base = E::ProgramExpression(*expression);
            }
            E::Add(a, b) => {
                indices.push(*b);
                base = *a;
            }
            E::ProgramExpression(ProgramExpression::Add(a, b)) => {
                indices.push(E::ProgramExpression(*b));
                base = E::ProgramExpression(*a);
            }
            E::ProgramExpression(ProgramExpression::AddressOf(target))
                if matches!(target.as_ref(), ProgramExpression::Index(_, _)) =>
            {
                let ProgramExpression::Index(a, b) = *target else {
                    unreachable!();
                };
                indices.push(E::ProgramExpression(*b));
                base = E::ProgramExpression(*a);
            }
            E::CUnary {
                op: CUnaryOp::AddressOf { member: None },
                operand,
            } if matches!(
                operand.as_ref(),
                E::Index(_, _) | E::ProgramExpression(ProgramExpression::Index(_, _))
            ) =>
            {
                match *operand {
                    E::Index(a, b) => {
                        indices.push(*b);
                        base = *a;
                    }
                    E::ProgramExpression(ProgramExpression::Index(a, b)) => {
                        indices.push(E::ProgramExpression(*b));
                        base = E::ProgramExpression(*a);
                    }
                    _ => unreachable!(),
                }
            }
            _ => break,
        }
    }
    let indices = indices
        .into_iter()
        .rev()
        .map(|index| Offset::capture(input, index))
        .collect::<Option<Vec<_>>>()?;
    let base_pointer = if indices.is_empty() && &base == expression {
        original.clone()
    } else {
        capture_pointer(input, &base)?
    };
    if pointee_name(&base_pointer)? != pointee {
        return None;
    }
    // Spell pointer addition as a surface sum. The C arithmetic printer
    // would otherwise cast it to the index type.
    let spelling = match expression {
        E::ProgramExpression(ProgramExpression::Add(a, b)) => add(
            E::ProgramExpression((**a).clone()),
            E::ProgramExpression((**b).clone()),
        ),
        _ => expression.clone(),
    };
    Some(Chain {
        original: PointerOperand {
            pointer: original,
            spelling,
        },
        base: PointerOperand {
            pointer: base_pointer,
            spelling: base,
        },
        indices,
    })
}

fn pointee_name(p: &Pointer) -> Option<&'static str> {
    let target = p.program_type().pointee()?;
    (target.is_numeric_scalar()
        && p.object_class().is_none_or(|class| {
            matches!(
                class,
                crate::kernel::effective_type::CAccessClass::Scalar(_)
            )
        }))
    .then(|| crate::kernel::program_type_spelling(target))
}

/// Complete pointer equalities already identify the operands. Only an
/// address-only comparison needs the declared pointer expressions.
fn chains(input: &Proof<'_>, goal: &Proposition, left: &E, right: &E) -> Option<(Chain, Chain)> {
    let [a, b] = match goal.written_pointer_equality() {
        Some((pair, true)) => pair,
        _ if is_pointer_equation(goal) => [
            capture_pointer(input, left)?,
            capture_pointer(input, right)?,
        ],
        _ => return None,
    };
    Some((chain(input, left, a)?, chain(input, right, b)?))
}

struct Emitter<'a> {
    proof: Proof<'a>,
    pointee: &'static str,
    sources: Vec<CitedPremise>,
    steps: usize,
}
impl<'a> Emitter<'a> {
    fn charge(&mut self) -> Result<(), ClickError> {
        self.steps += 1;
        if self.steps > 4096 || crate::instrumentation::deadline_exceeded_with_work(1) {
            return Err(self
                .proof
                .step_error("pointer translation reached its work or 4096-step bound"));
        }
        Ok(())
    }
    fn close(&mut self) -> Result<(), ClickError> {
        self.charge()?;
        self.proof = self.proof.driver().apply_step(ProofStep::CloseByFact)?;
        Ok(())
    }
    fn law(
        &mut self,
        name: &str,
        arguments: Vec<E>,
        premises: &[CitedPremise],
    ) -> Result<(), ClickError> {
        self.charge()?;
        let application = TheoremApplication {
            name: format!("click::integer::{name}"),
            arguments: arguments.into(),
        };
        self.proof = self
            .proof
            .driver()
            .apply_cited_planned_theorem(application, premises)?;
        Ok(())
    }

    fn known(&mut self, claim: CitedPremise) -> Result<CitedPremise, ClickError> {
        self.charge()?;
        let (proof, cited) = self.proof.driver().have_by_fact(claim)?;
        self.proof = proof;
        self.sources.push(cited.clone());
        Ok(cited)
    }

    fn arithmetic(&mut self, claim: CitedPremise) -> Result<CitedPremise, ClickError> {
        self.charge()?;
        let defined = matches!(claim.spelling, SyntaxProposition::Defined { .. });
        let scope = self
            .proof
            .driver()
            .open_have_kernel(claim.kernel, claim.spelling)?;
        let closed = if defined
            && let Some(closed) =
                attempt::candidate_outcome(scope.driver().try_signed_definedness_bounds(
                    crate::kernel::SignedDefinedWidth::Int32,
                    self.sources.clone(),
                ))?
                .flatten()
        {
            closed
        } else {
            scope.driver().apply_cited_arithmetic(&self.sources)?
        };
        let (proof, cited) = closed.join_cited()?;
        self.proof = proof;
        self.sources.push(cited.clone());
        Ok(cited)
    }

    fn observe(&self, index: &Offset) -> Result<Operand, ClickError> {
        index.observed().ok_or_else(|| {
            self.proof
                .step_error("unavailable integer reading of a pointer index")
        })
    }

    fn shifted(&self, base: &PointerOperand, index: &Offset) -> Result<PointerOperand, ClickError> {
        base.offset(index).ok_or_else(|| {
            self.proof
                .step_error("unsupported scalar pointer translation")
        })
    }

    fn index_sum(
        &mut self,
        left: &Offset,
        right: &Offset,
    ) -> Result<(Offset, CitedPremise), ClickError> {
        let sum = left.sum(right);
        let exact = self
            .observe(left)?
            .sum_or_difference(self.observe(right)?, false);
        let guard = match sum.kind {
            Index::Signed => {
                CitedPremise::signed_sum_domain(sum.word.operand_view(), &sum.spelling)
                    .ok_or_else(|| self.proof.step_error("missing signed index sum domain"))?
            }
            Index::Unsigned => {
                let maximum = BigInt::from(u64::MAX);
                let mut claim =
                    CitedPremise::integer_bound(&exact.term, exact.surface.clone(), maximum, true);
                if let SyntaxProposition::Comparison { right, .. } = &mut claim.spelling {
                    *right =
                        super::super::surface_synthesis::integer_typed_expression(right.clone());
                }
                claim
            }
        };
        let guard = self.arithmetic(guard)?;
        self.law(
            &format!("{}_add_to_integer", sum.kind.name()),
            vec![left.spelling.clone(), right.spelling.clone()],
            std::slice::from_ref(&guard),
        )?;
        // The observation law has one conclusion, even if already known.
        let [identity] = self.proof.checked_facts() else {
            return Err(self
                .proof
                .step_error("pointer addition requires the checked sum identity"));
        };
        let spelling = equality(self.observe(&sum)?.surface, exact.surface);
        self.sources.push(CitedPremise {
            kernel: identity.clone(),
            spelling,
        });
        Ok((sum, guard))
    }

    fn prepare_index(&mut self, index: &Offset, depth: usize) -> Result<(), ClickError> {
        if depth >= 64 {
            return Err(self
                .proof
                .step_error("pointer index source depth bound reached"));
        }
        // A saved local whose producer is a sum does not evaluate the sum
        // again. Only descend through an addition in the written argument.
        let Some((format, MachineBinaryOp::Add, words)) = index.word.operand_view().binary() else {
            return Ok(());
        };
        let Some(spellings) = integer_composition::written_arithmetic_operands(
            &index.spelling,
            format,
            MachineBinaryOp::Add,
        ) else {
            return Ok(());
        };
        if format != index.kind.format() {
            return Err(self
                .proof
                .step_error("unsupported mixed pointer index formats"));
        }
        let [a, b] = [0, 1].map(|i| Offset {
            word: StoredMachineTerm::new(format, words[i].root().clone()),
            spelling: spellings[i].clone(),
            kind: index.kind,
        });
        self.prepare_index(&a, depth + 1)?;
        self.prepare_index(&b, depth + 1)?;
        self.index_sum(&a, &b)?;
        Ok(())
    }

    fn normalize(&mut self, chain: &Chain, kind: Index) -> Result<Offset, ClickError> {
        let indices = chain
            .indices
            .iter()
            .map(|index| index.at_width(kind))
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| {
                self.proof
                    .step_error("unsupported mixed pointer index formats")
            })?;
        for index in &indices {
            self.prepare_index(index, 0)?;
        }
        let Some(mut index) = indices.first().cloned() else {
            return Ok(kind.literal(0));
        };
        for next in &indices[1..] {
            let (sum, guard) = self.index_sum(&index, next)?;
            self.law(
                &format!("{}_pointer_add_associate_{}", self.pointee, kind.name()),
                vec![
                    chain.base.spelling.clone(),
                    index.spelling.clone(),
                    next.spelling.clone(),
                ],
                &[guard],
            )?;
            index = sum;
            if self.proof.focused_discharged() {
                return Ok(index);
            }
        }
        self.known(chain.original.equal_to(&self.shifted(&chain.base, &index)?))?;
        Ok(index)
    }
}

fn is_pointer_equation(goal: &Proposition) -> bool {
    let Proposition::ConditionIs(condition, true) = goal else {
        return false;
    };
    let view = condition.operand_view();
    view.pointer_addresses().is_some()
        || view.pointer_values().is_some()
        || view.pointer_offsets().is_some()
}

impl<'a> crate::surface::proof::ProofSearch<'a> {
    /// Ambient discovery selects bounded connected premises; replay keeps the
    /// identical selected-source emitter used by deduce.
    pub(in crate::surface::proof) fn try_pointer_translation_closure(
        input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_pointer_translation_closure");
        let Some(goal) = input.goal() else {
            return Ok(None);
        };
        if !is_pointer_equation(goal) {
            return Ok(None);
        }
        let goal_spelling = input.goal_spelling();
        let Some(SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        }) = goal_spelling.as_ref()
        else {
            return Ok(None);
        };
        let Some((a, b)) = chains(input, goal, left, right) else {
            return Ok(None);
        };
        if ![&a, &b].into_iter().any(|c| {
            c.indices.len() > 1
                || c.indices.iter().any(|index| {
                    matches!(
                        &index.spelling,
                        E::Add(..) | E::ProgramExpression(ProgramExpression::Add(..))
                    )
                })
        }) {
            return Ok(None);
        }
        let Some(candidates) =
            crate::kernel::search::proposition_search::arithmetic_connected_premises(
                input.facts().assumptions(),
                goal,
            )
        else {
            return Ok(None);
        };
        if candidates.len() > 64 {
            return Ok(None);
        }
        let Some(pairs) = Self::resolve_solve_premises(input, &candidates, &[]) else {
            return Ok(None);
        };
        let sources = pairs
            .iter()
            .map(CitedPremise::from_pair)
            .collect::<Vec<_>>();
        Self::try_pointer_translation_using(input, &sources)
    }

    pub(in crate::surface::proof) fn try_pointer_translation_using(
        input: &Proof<'a>,
        sources: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_pointer_translation_using");
        let Some(goal) = input.goal().filter(|goal| is_pointer_equation(goal)) else {
            return Ok(None);
        };
        let goal_spelling = input.goal_spelling();
        let Some(SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        }) = goal_spelling.as_ref()
        else {
            return Ok(None);
        };
        let Some((left, right)) = chains(input, goal, left, right) else {
            return Ok(None);
        };
        if let (Proposition::ConditionIs(condition, true), [a], [b]) =
            (goal, left.indices.as_slice(), right.indices.as_slice())
            && crate::kernel::proof::fact_reasoning::pointer_projection_source(condition).is_some()
            && let Some(index) = [a, b]
                .into_iter()
                .find(|index| index.kind == Index::Unsigned)
            && let Some(observed) = index.observed()
        {
            let bound = CitedPremise::integer_bound(
                &observed.term,
                observed.surface,
                BigInt::from(i32::MAX),
                true,
            );
            let scope = input
                .driver()
                .open_have_kernel(bound.kernel, bound.spelling)?;
            if let Some(closed) = scope.driver().try_integer_composition_using(sources)? {
                let proof = closed.join()?.driver().apply_step(ProofStep::CloseByFact)?;
                return Ok(proof.focused_discharged().then_some(proof));
            }
        }
        let Some(pointee) = pointee_name(&left.original.pointer) else {
            return Ok(None);
        };
        if pointee_name(&right.original.pointer) != Some(pointee) {
            return Ok(None);
        }
        let mut relations = Vec::new();
        for CitedPremise {
            kernel,
            spelling: source,
        } in sources
        {
            if !input.facts().listed_premise_available(kernel, &[], false) {
                return Ok(None);
            }
            if let SyntaxProposition::Comparison {
                left,
                operator: ComparisonOperator::Equal,
                right,
            } = source
                && let Some((a, b)) = chains(input, kernel, left, right)
            {
                relations.push((a, b));
            }
        }
        let mut kind = None;
        for c in std::iter::once(&left)
            .chain(std::iter::once(&right))
            .chain(relations.iter().flat_map(|(a, b)| [a, b]))
        {
            for index in &c.indices {
                if index.signed_literal().is_some() {
                    continue;
                }
                if kind.is_some_and(|kind| kind != index.kind) {
                    return Ok(None);
                }
                kind = Some(index.kind);
            }
        }
        let kind = kind.unwrap_or(Index::Signed);
        let mut emitter = Emitter {
            proof: input.clone(),
            pointee,
            sources: sources.to_vec(),
            steps: 0,
        };
        let attempt = (|| -> Result<Option<Proof<'a>>, ClickError> {
            let c = emitter.normalize(&left, kind)?;
            if emitter.proof.focused_discharged() {
                return Ok(Some(emitter.proof.clone()));
            }
            let d = emitter.normalize(&right, kind)?;
            if emitter.proof.focused_discharged() {
                return Ok(Some(emitter.proof.clone()));
            }
            if emitter.shifted(&left.base, &c)?.pointer == emitter.shifted(&right.base, &d)?.pointer
            {
                emitter.close()?;
                return Ok(Some(emitter.proof.clone()));
            }
            if left.base.pointer == right.base.pointer {
                relations.push((
                    Chain {
                        original: left.base.clone(),
                        base: left.base.clone(),
                        indices: vec![],
                    },
                    Chain {
                        original: right.base.clone(),
                        base: right.base.clone(),
                        indices: vec![],
                    },
                ));
            }
            for (a, b) in relations {
                for (a, b) in [(a.clone(), b.clone()), (b, a)] {
                    if a.base.pointer != left.base.pointer || b.base.pointer != right.base.pointer {
                        continue;
                    }
                    let a = emitter.normalize(&a, kind)?;
                    let b = emitter.normalize(&b, kind)?;
                    let start = emitter.sources.len();
                    let relation = emitter
                        .shifted(&left.base, &a)?
                        .equal_to(&emitter.shifted(&right.base, &b)?);
                    let relation = emitter.known(relation)?;
                    let left_delta = emitter
                        .observe(&c)?
                        .sum_or_difference(emitter.observe(&a)?, true);
                    let right_delta = emitter
                        .observe(&d)?
                        .sum_or_difference(emitter.observe(&b)?, true);
                    let delta = emitter.arithmetic(left_delta.equal_to(&right_delta))?;
                    let mut premises = vec![relation, delta];
                    premises.extend_from_slice(&emitter.sources[..start]);
                    emitter.law(
                        &format!("{}_pointer_translate_{}", emitter.pointee, kind.name()),
                        vec![
                            left.base.spelling.clone(),
                            right.base.spelling.clone(),
                            a.spelling,
                            b.spelling,
                            c.spelling.clone(),
                            d.spelling.clone(),
                        ],
                        &premises,
                    )?;
                    if !emitter.proof.focused_discharged() {
                        emitter.close()?;
                    }
                    return Ok(Some(emitter.proof.clone()));
                }
            }
            Ok(None)
        })();
        attempt::candidate_outcome(attempt).map(Option::flatten)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface::{
        expand_c_claim_source_by_label, verify_c_sources, without_implicit_solve,
    };
    fn replay(source: &str) {
        let expanded = expand_c_claim_source_by_label(
            source,
            &[],
            &crate::surface::claim_labels::claim(source, &[], "‸ensures"),
        )
        .unwrap_or_else(|e| panic!("{}\n{source}", e.message()));
        assert!(!expanded.contains("normalize("), "{source}\n{expanded}");
        assert!(!expanded.contains("solve("), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &[]))
            .unwrap_or_else(|e| panic!("{}\n{expanded}", e.message()));
    }
    #[test]
    fn pointer_offsets_close_rewritten_numeric_object_address_equality() {
        let source = r#"
theorem rewritten_pointer_add_associate(p: uint8*, q: uint8*, i: uint64, j: uint64) {
    requires q == p + i;
    requires i <= 100u64;
    requires j <= 100u64;
    ensures q + j == p + (i + j) by {
        rewrite(q, p + i);
        deduce(i <= 100u64, j <= 100u64);
    }
}
"#;
        replay(source);
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: scalar pointer offset laws and strict expansion replay"]
    fn pointer_offsets_expand_without_normalize() {
        let mut failures = Vec::new();
        for ty in [
            "uint8",
            "int8",
            "uint16",
            "int16",
            "uint32",
            "int32",
            "uint64",
            "int64",
            "float",
            "double",
            "const uint8",
        ] {
            for (index, bounds) in [
                ("int32", "0<=i;i<=100;0<=j;j<=100;"),
                ("uint64", "i<=100u64;j<=100u64;"),
            ] {
                let requires = bounds
                    .split(';')
                    .filter(|p| !p.is_empty())
                    .map(|p| format!("requires {p};"))
                    .collect::<String>();
                let arguments = bounds.trim_end_matches(';').replace(';', ",");
                let source = format!(
                    "theorem translated(p: {ty}*,i:{index},j:{index}) {{ {requires} ensures (p+i)+j==p+(i+j) by {{deduce({arguments});}} }}"
                );
                if std::panic::catch_unwind(|| replay(&source)).is_err() {
                    failures.push(source);
                }
            }
        }
        for (parameters, bounds, goal) in [
            ("p:int32*,q:int32*", "p==q+3;", "p+1==q+4"),
            (
                "p:int32*,q:int32*,i:int32,j:int32,k:int32",
                "p+i==q+j;0<=i;i<=100;0<=j;j<=100;0<=k;k<=10;",
                "p+(i+k)==q+(j+k)",
            ),
            (
                "p:uint8*,i:int32,j:int32",
                "0<=i;i<=100;0<=j;j<=100;",
                "(p+i)+j==(p+j)+i",
            ),
            (
                "p:int32*,q:int32*,i:uint64,j:uint64,k:uint64",
                "p+i==q+j;i<=100u64;j<=100u64;k<=10u64;",
                "p+(i+k)==q+(j+k)",
            ),
            (
                "p:int32*,q:int32*,n:uint64,k:uint64",
                "p==q+(n-k);to_integer(n-k)<18446744073709551615;",
                "p+1==q+((n-k)+1u64)",
            ),
        ] {
            let requires = bounds
                .split(';')
                .filter(|p| !p.is_empty())
                .map(|p| format!("requires {p};"))
                .collect::<String>();
            let arguments = bounds.trim_end_matches(';').replace(';', ",");
            for tactic in [format!("deduce({arguments});"), "close();".into()] {
                let source = format!(
                    "theorem translated({parameters}) {{ {requires} ensures {goal} by {{ {tactic} }} }}"
                );
                if std::panic::catch_unwind(|| replay(&source)).is_err() {
                    failures.push(source);
                }
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: pointer translation missing-premise and overflow controls"]
    fn pointer_offsets_do_not_borrow_relations_or_allow_wrapping() {
        for source in [
            "theorem bad(p:int32*,q:int32*) {requires p==q+3;ensures p+1==q+4 by {deduce();}}",
            "theorem bad(p:int32*,q:int32*) {requires p==q+3;ensures p+1==q+5 by {deduce(p==q+3);}}",
            "theorem bad(p:int32*,i:uint64) {requires i==18446744073709551615u64;ensures (p+i)+1u64==p+(i+1u64) by {deduce(i==18446744073709551615u64);}}",
            "theorem bad(p:int32*,q:int32*) {requires address(p)==address(q);ensures p+1==q+2 by {deduce(address(p)==address(q));}}",
        ] {
            crate::surface::parse(source).unwrap();
            assert!(verify_c_sources(source, &[]).is_err(), "{source}");
        }
    }
    #[derive(Clone, Debug, PartialEq, Eq)]
    enum Value {
        Number(BigInt),
        Pointer(u8, u8, BigInt),
    }
    fn model(e: &E, values: &BTreeMap<String, Value>, width: u32) -> Value {
        match e {
            E::Binding(name)
            | E::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => values[name].clone(),
            E::IntegerContext(e) => model(e, values, width),
            E::Call { name, arguments } if name == "to_integer" => {
                model(&arguments[0], values, width)
            }
            E::Add(a, b) => match (model(a, values, width), model(b, values, width)) {
                (Value::Pointer(block, domain, a), Value::Number(b)) => {
                    Value::Pointer(block, domain, a + b * width)
                }
                (Value::Number(a), Value::Number(b)) => Value::Number(a + b),
                other => panic!("unexpected pointer law add: {other:?}"),
            },
            E::Subtract(a, b) => match (model(a, values, width), model(b, values, width)) {
                (Value::Number(a), Value::Number(b)) => Value::Number(a - b),
                _ => panic!("unexpected pointer law subtraction"),
            },
            _ => panic!("unexpected pointer law expression: {e:?}"),
        }
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: parsed pointer translation axioms against exact coordinate models"]
    fn pointer_translation_axioms_match_independent_coordinate_models() {
        let library = crate::surface::standard_library_theorem_definitions().unwrap();
        for (name, samples) in [
            (
                "pointer_translate_int32",
                vec![
                    BigInt::from(i32::MIN),
                    (-1).into(),
                    0.into(),
                    1.into(),
                    BigInt::from(i32::MAX),
                ],
            ),
            (
                "pointer_translate_uint64",
                vec![
                    0.into(),
                    1.into(),
                    2.into(),
                    BigInt::from(1u64 << 63),
                    BigInt::from(u64::MAX),
                ],
            ),
        ] {
            for law in library
                .iter()
                .filter(|law| law.name().ends_with(&format!("_{name}")))
            {
                let mut applicable = 0;
                for width in [1, 2, 4, 8, 24] {
                    for a in &samples {
                        for b in &samples {
                            for c in &samples {
                                for d in &samples {
                                    for perturb in [0, 1] {
                                        for block in [0, 1] {
                                            for domain in [0, 1] {
                                                for full in [false, true] {
                                                    let origin: BigInt =
                                                        (BigInt::one() << 80usize) + 17;
                                                    let mut values = BTreeMap::from([
                                                        (
                                                            "p".into(),
                                                            Value::Pointer(0, 0, origin.clone()),
                                                        ),
                                                        (
                                                            "q".into(),
                                                            Value::Pointer(
                                                                block,
                                                                domain,
                                                                origin + (a - b) * width + perturb,
                                                            ),
                                                        ),
                                                    ]);
                                                    for (n, v) in
                                                        [("a", a), ("b", b), ("c", c), ("d", d)]
                                                    {
                                                        values.insert(
                                                            n.into(),
                                                            Value::Number(v.clone()),
                                                        );
                                                    }
                                                    let holds = |p: &SyntaxProposition| {
                                                        let SyntaxProposition::Comparison {
                                                            left,
                                                            operator: ComparisonOperator::Equal,
                                                            right,
                                                        } = p
                                                        else {
                                                            panic!(
                                                                "unexpected pointer axiom proposition"
                                                            )
                                                        };
                                                        match (
                                                            model(left, &values, width),
                                                            model(right, &values, width),
                                                        ) {
                                                            (
                                                                Value::Pointer(a, ad, x),
                                                                Value::Pointer(b, bd, y),
                                                            ) => {
                                                                a == b
                                                                    && (!full || ad == bd)
                                                                    && x == y
                                                            }
                                                            (a, b) => a == b,
                                                        }
                                                    };
                                                    if law.requires().iter().all(|r| {
                                                        let Requirement::Proposition(p) = r else {
                                                            panic!("pointer axiom resource premise")
                                                        };
                                                        holds(p)
                                                    }) {
                                                        applicable += 1;
                                                        for ensure in law.ensures() {
                                                            let Ensure::Proposition(p) =
                                                                ensure.ensure()
                                                            else {
                                                                panic!(
                                                                    "pointer axiom resource conclusion"
                                                                )
                                                            };
                                                            assert!(holds(p), "{name} {values:?}");
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                assert!(applicable > 10, "pointer oracle must not be vacuous");
            }
        }
    }
}
