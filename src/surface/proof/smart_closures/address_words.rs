//! Bounded discovery of explicit unsigned-word proofs around aligned addresses.
//! Reads and calls are opaque. Every simplification is a named word law or a
//! goal-local calculation; selected alignment facts are retained in applications.
use super::*;
use SyntaxTerm as E;

use crate::kernel::KernelTerm;
use std::rc::Rc;

const WORD: MachineIntegerType = MachineIntegerType::UInt64;

/// Keep the evaluated word and the tree a certificate must write together.
/// In particular, evaluation can erase a mask or distribute it over an OR.
/// The corresponding word law still needs the original operands.
#[derive(Clone)]
struct Word {
    value: KernelTerm,
    form: Rc<Form>,
}

#[derive(PartialEq, Eq)]
enum Form {
    Atom(E),
    Binary(MachineBinaryOp, Word, Word),
    Cast(Word),
}

impl PartialEq for Word {
    fn eq(&self, other: &Self) -> bool {
        self.form == other.form && self.same_value(other)
    }
}

impl Eq for Word {}

impl Word {
    // A pointer recovered from a word can have a distinct producer on each
    // read. Match its numeric observation and retain the original producer
    // for the proof. The same spelling at a different state need not match.
    fn same_value(&self, other: &Self) -> bool {
        self.value == other.value || self.operand().retain(WORD) == other.operand().retain(WORD)
    }

    fn atom(value: KernelTerm, spelling: E) -> Self {
        Self {
            value,
            form: Rc::new(Form::Atom(spelling)),
        }
    }

    fn binary(op: MachineBinaryOp, a: Self, b: Self) -> Self {
        // The specification reduces masks as it reads them, but only folds
        // arithmetic on literals. Keep (x + k) - k for the cancellation law.
        let operands = [a.value.clone(), b.value.clone()];
        let value = if matches!(op, MachineBinaryOp::BitwiseAnd | MachineBinaryOp::BitwiseOr)
            || (a.operand().written_literal_bits().is_some()
                && b.operand().written_literal_bits().is_some())
        {
            KernelTerm::uint64_total_binary(op, operands).expect("total word operation")
        } else {
            KernelTerm::machine_binary_shared(WORD, op, operands)
        };
        Self {
            value,
            form: Rc::new(Form::Binary(op, a, b)),
        }
    }

    fn operand(&self) -> MachineOperandView<'_> {
        MachineOperandView::Shared(&self.value)
    }

    fn constant(&self) -> Option<u64> {
        crate::kernel::proof::arithmetic_special::unsigned_word_constant_for_discovery(
            self.operand(),
        )
    }

    fn source(&self) -> Option<&E> {
        match &*self.form {
            Form::Atom(source) => Some(source),
            _ => None,
        }
    }

    fn spelling(&self) -> E {
        match &*self.form {
            Form::Atom(source) => source.clone(),
            Form::Cast(inner) => cast_word(inner.spelling()),
            Form::Binary(op, a, b) => {
                let (a, b) = (Box::new(a.spelling()), Box::new(b.spelling()));
                match op {
                    MachineBinaryOp::Add => E::Add(a, b),
                    MachineBinaryOp::Subtract => E::Subtract(a, b),
                    MachineBinaryOp::Multiply => E::Multiply(a, b),
                    MachineBinaryOp::BitwiseAnd => E::BitwiseAnd(a, b),
                    MachineBinaryOp::BitwiseOr => E::BitwiseOr(a, b),
                    _ => unreachable!("not a word law"),
                }
            }
        }
    }

    fn comparison(&self, operator: ComparisonOperator, right: &Self) -> Option<Proposition> {
        let relation = match operator {
            ComparisonOperator::Equal | ComparisonOperator::NotEqual => CompareRelation::Equal,
            ComparisonOperator::LessThan => CompareRelation::LessThan,
            ComparisonOperator::LessEqual => CompareRelation::LessEqual,
            ComparisonOperator::GreaterThan => CompareRelation::GreaterThan,
            ComparisonOperator::GreaterEqual => CompareRelation::GreaterEqual,
            ComparisonOperator::In => return None,
        };
        // Use the specification's comparison, including the shared signed
        // observation of 64-bit equality. Keep literal guards such as 5 == 5.
        Some(Proposition::condition_is(
            crate::kernel::machine_integer::comparison::logical_condition_for_operand_views(
                WORD,
                relation,
                [self.operand(), right.operand()],
            ),
            operator != ComparisonOperator::NotEqual,
        ))
    }

    fn relation(&self, operator: ComparisonOperator, right: &Self) -> CitedPremise {
        CitedPremise {
            kernel: self.comparison(operator, right).expect("a word comparison"),
            spelling: SyntaxProposition::Comparison {
                left: cast_word(self.spelling()),
                operator,
                right: cast_word(right.spelling()),
            },
        }
    }
}

fn literal(n: u64) -> E {
    E::ProgramExpression(ProgramExpression::value(
        crate::kernel::ProgramValue::uint64_literal(n),
    ))
}
fn number(n: u64) -> Word {
    Word::atom(
        KernelTerm::written_machine_literal(WORD, n.into()),
        literal(n),
    )
}
fn complement(mask: u64) -> Word {
    Word::atom(
        KernelTerm::written_machine_literal(WORD, (!mask).into()),
        E::BitwiseNot(Box::new(literal(mask))),
    )
}
fn eq(a: Word, b: Word) -> CitedPremise {
    a.relation(ComparisonOperator::Equal, &b)
}
fn and(a: Word, b: Word) -> Word {
    Word::binary(MachineBinaryOp::BitwiseAnd, a, b)
}
fn or(a: Word, b: Word) -> Word {
    Word::binary(MachineBinaryOp::BitwiseOr, a, b)
}
fn add(a: Word, b: Word) -> Word {
    Word::binary(MachineBinaryOp::Add, a, b)
}
fn sub(a: Word, b: Word) -> Word {
    Word::binary(MachineBinaryOp::Subtract, a, b)
}

struct Identity {
    claim: CitedPremise,
    law: Option<(TheoremApplication, Vec<CitedPremise>)>,
}

fn address(pointer: E) -> E {
    let mut result = cast_word(pointer);
    if let E::CUnary {
        op: CUnaryOp::Cast(CastShape { integer_mode, .. }),
        ..
    } = &mut result
    {
        *integer_mode = crate::kernel::IntegerCastMode::Standard;
    }
    result
}
fn cast_word(operand: E) -> E {
    // Native operators keep their authoritative C tree. A bare Surface Add
    // would otherwise be reinterpreted as an exact Integer operation.
    let operand = crate::surface::lowering::contract_expression_as_program_expression(&operand)
        .map(E::ProgramExpression)
        .unwrap_or(operand);
    E::CUnary {
        operand: Box::new(operand),
        op: CUnaryOp::Cast(CastShape::new(
            ProgramType::UInt64,
            crate::kernel::IntegerCastMode::CConversion,
        )),
    }
}
// Both sides of a final word rewrite are cast to uint64 by eq(). An
// additional outer uint64 cast contributes nothing there. Keep all inner
// operations, narrower casts and program-point selectors intact.
fn same_word(original: &E, normal: &E) -> bool {
    if original == normal {
        return true;
    }
    let operand = match original {
        E::CUnary {
            op:
                CUnaryOp::Cast(CastShape {
                    target_type: ProgramType::UInt64,
                    ..
                }),
            operand,
        } => operand.as_ref(),
        _ => return false,
    };
    operand == normal || cast_word(operand.clone()) == cast_word(normal.clone())
}

fn address_pointer(e: &E) -> Option<E> {
    match e {
        E::Call { name, arguments } if name == "address" => arguments.first().cloned(),
        E::ProgramExpression(ProgramExpression::Cast {
            expression,
            target_type: ProgramType::UInt64,
            ..
        }) => Some(E::ProgramExpression(expression.as_ref().clone())),
        E::CUnary {
            operand,
            op:
                CUnaryOp::Cast(CastShape {
                    target_type: ProgramType::UInt64,
                    ..
                }),
        } => Some(operand.as_ref().clone()),
        _ => None,
    }
}
fn sum_operands(e: &E) -> Option<(E, E)> {
    match e {
        E::Add(a, b) => Some((a.as_ref().clone(), b.as_ref().clone())),
        E::ProgramExpression(ProgramExpression::Add(a, b)) => Some((
            E::ProgramExpression(a.as_ref().clone()),
            E::ProgramExpression(b.as_ref().clone()),
        )),
        _ => None,
    }
}
fn named_word(e: &E) -> bool {
    match e {
        E::Binding(_)
        | E::ProgramBinding(_)
        | E::Field { .. }
        | E::Index(..)
        | E::ArrayIndex { .. }
        | E::ProgramExpression(
            ProgramExpression::Variable(_)
            | ProgramExpression::Load(_)
            | ProgramExpression::TypedLoad { .. },
        )
        | E::CUnary {
            op: CUnaryOp::Load | CUnaryOp::TypedLoad(_),
            ..
        } => true,
        E::At { expression, .. } | E::Old(expression) => named_word(expression),
        _ => false,
    }
}

fn alignment_mask(expression: &E) -> Option<(E, &E)> {
    match expression {
        E::BitwiseAnd(base, mask) => Some((base.as_ref().clone(), mask)),
        // A raised Integer observation of the masked word reads it through a
        // `uint64` cast; the low bits the mask keeps are the word's own.
        E::CUnary {
            operand,
            op:
                CUnaryOp::Cast(CastShape {
                    target_type: ProgramType::UInt64,
                    ..
                }),
        } => alignment_mask(operand),
        E::At {
            selector,
            expression,
        } => {
            let (base, mask) = alignment_mask(expression)?;
            Some((
                E::At {
                    selector: selector.clone(),
                    expression: Box::new(base),
                },
                mask,
            ))
        }
        _ => None,
    }
}
/// A rewrite's result: final, or to be normalized again by the caller.
enum Rewritten {
    Done(Word),
    Again(Word),
}
struct Words<'p, 'a> {
    input: &'p Proof<'a>,
    alignments: Vec<(Word, u64, CitedPremise)>,
    steps: Vec<Identity>,
    written_steps: usize,
    aliases: Vec<(Word, Word)>,
    active_aliases: std::collections::HashSet<usize>,
    /// The terms being normalized on the current recursion path. A rewrite
    /// that leads back to one of them makes no progress.
    normalizing: Vec<Word>,
}
/// The program value of `e`, or `None` when `e` is not a program value, as
/// for a mathematical `to_integer(..)` observation. Address words only
/// rewrite machine words, so such a term stays an opaque atom and the closer
/// misses on it instead of failing the search.
fn program_value(input: &Proof<'_>, e: &E) -> Option<crate::kernel::StoredProgramValue> {
    input.capture_program_argument(e).ok()
}

impl<'p, 'a> Words<'p, 'a> {
    fn new(input: &'p Proof<'a>) -> Self {
        Self {
            input,
            alignments: Vec::new(),
            steps: Vec::new(),
            written_steps: 0,
            aliases: Vec::new(),
            active_aliases: std::collections::HashSet::new(),
            normalizing: Vec::new(),
        }
    }

    fn charge(&self, depth: usize) -> Result<(), ClickError> {
        if depth > 128
            || self.written_steps > 4096
            || crate::instrumentation::deadline_exceeded_with_work(1)
        {
            return Err(self
                .input
                .step_error("Address-word expansion reached its work, depth or 4096-step bound"));
        }
        Ok(())
    }
    /// Read a source operand at its own program point. A non-word is never
    /// decomposed as word arithmetic. Keep the source conversion on an index
    /// so the generated pointer theorem observes its declared signed type.
    fn read(&self, e: &E, depth: usize) -> Result<Option<Word>, ClickError> {
        self.charge(depth)?;
        let Some(captured) = program_value(self.input, e) else {
            return Ok(None);
        };
        let numeric = captured.retained().numeric_value();
        let Some((format, word)) = numeric.value().written_machine() else {
            return Ok(None);
        };
        let view = word.written_input_view();
        if format != WORD {
            if let Some(n) = view.written_literal().and_then(|l| l.constant_at(format)) {
                let mask: BigInt = (BigInt::one() << 64usize) - BigInt::one();
                return Ok((n.to_integer() & mask)
                    .to_u64()
                    .map(|n| Word::atom(number(n).value, e.clone())));
            }
            return Ok(None);
        }
        let value = view.root().with_machine_observation_type(WORD);
        if view.binary().is_some_and(|(ty, _, _)| ty == WORD) {
            let parts = match e {
                E::Add(a, b) => Some((MachineBinaryOp::Add, a, b)),
                E::Subtract(a, b) => Some((MachineBinaryOp::Subtract, a, b)),
                E::BitwiseAnd(a, b) => Some((MachineBinaryOp::BitwiseAnd, a, b)),
                E::BitwiseOr(a, b) => Some((MachineBinaryOp::BitwiseOr, a, b)),
                E::Multiply(a, b) => Some((MachineBinaryOp::Multiply, a, b)),
                E::CUnary {
                    operand,
                    op:
                        CUnaryOp::Cast(CastShape {
                            target_type: ProgramType::UInt64,
                            ..
                        }),
                } if sum_operands(operand).is_none() => {
                    if let Some(inner) = self.read(operand, depth + 1)?
                        && value == inner.value
                    {
                        return Ok(Some(Word {
                            value,
                            form: Rc::new(Form::Cast(inner)),
                        }));
                    }
                    None
                }
                _ => None,
            };
            if let Some((op, a, b)) = parts
                && let Some(a) = self.read(a, depth + 1)?
                && let Some(b) = self.read(b, depth + 1)?
            {
                return Ok(Some(Word {
                    value,
                    form: Rc::new(Form::Binary(op, a, b)),
                }));
            }
        }
        Ok(Some(Word::atom(value, e.clone())))
    }

    fn record(
        &mut self,
        a: Word,
        b: Word,
        law: Option<(TheoremApplication, Vec<CitedPremise>)>,
    ) -> Result<(), ClickError> {
        self.charge(0)?;
        if a != b {
            self.written_steps =
                self.written_steps
                    .saturating_add(if law.is_some() { 4 } else { 3 });
            self.charge(0)?;
            self.steps.push(Identity {
                claim: eq(a, b),
                law,
            });
        }
        Ok(())
    }

    fn known(&mut self, a: Word, b: Word) -> Result<(), ClickError> {
        self.record(a, b, None)
    }

    fn law(
        &mut self,
        name: &str,
        arguments: Vec<Word>,
        premises: Vec<CitedPremise>,
        a: Word,
        b: Word,
    ) -> Result<(), ClickError> {
        let application = TheoremApplication {
            name: format!("click::integer::{name}"),
            arguments: arguments
                .iter()
                .map(Word::spelling)
                .collect::<Vec<_>>()
                .into(),
        };
        self.record(a, b, Some((application, premises)))
    }

    fn aligned(&mut self, base: &Word, mask: u64) -> Result<Option<CitedPremise>, ClickError> {
        for (source, large, fact) in self.alignments.clone() {
            self.charge(0)?;
            if large & mask != mask || !base.same_value(&source) {
                continue;
            }
            let result = eq(and(base.clone(), number(mask)), number(0));
            if mask != large {
                self.law(
                    "uint64_mask_subset",
                    vec![base.clone(), number(large), number(mask)],
                    vec![fact, eq(and(number(large), number(mask)), number(mask))],
                    and(base.clone(), number(mask)),
                    number(0),
                )?;
            }
            return Ok(Some(result));
        }
        Ok(None)
    }
    fn offset(&mut self, e: &Word, depth: usize) -> Result<Option<Word>, ClickError> {
        let Some(pointer) = e.source().and_then(address_pointer) else {
            return Ok(None);
        };
        let Some((base, index)) = sum_operands(&pointer) else {
            return Ok(None);
        };
        let Some(captured) = program_value(self.input, &base) else {
            return Ok(None);
        };
        let Some(p) = captured.pointer() else {
            return Ok(None);
        };
        let Some(element) = p
            .program_type()
            .pointee()
            .filter(|ty| ty.is_numeric_scalar() && ty.byte_width() <= 8)
        else {
            return Ok(None);
        };
        let (name, width) = (
            crate::kernel::program_type_spelling(element),
            u64::from(element.byte_width()),
        );
        if p.object_class().is_some_and(|class| {
            !matches!(
                class,
                crate::kernel::effective_type::CAccessClass::Scalar(_)
            )
        }) {
            return Ok(None);
        }
        let index_type = match program_value(self.input, &index)
            .as_ref()
            .and_then(|index| index.value().written_machine())
        {
            Some((MachineIntegerType::Int32, _)) => "int32",
            Some((MachineIntegerType::Int64, _)) => "int64",
            _ => return Ok(None),
        };
        let (Some(address), Some(index_word)) = (
            self.read(&address(base.clone()), depth + 1)?,
            self.read(&cast_word(index.clone()), depth + 1)?,
        ) else {
            return Ok(None);
        };
        let bytes = Word::binary(MachineBinaryOp::Multiply, index_word, number(width));
        let result = add(address, bytes);
        let application = TheoremApplication {
            name: format!("click::integer::{name}_pointer_add_address_{index_type}"),
            arguments: vec![base, index].into(),
        };
        self.record(e.clone(), result.clone(), Some((application, vec![])))?;
        Ok(Some(self.normalize(&result, depth + 1)?))
    }
    // Returning paths can name an offset pointer as `result`. Discover the
    // constant displacement from a selected base, then retain both the exact
    // goal-local identity and the named element-offset application.
    fn relative_offset(&mut self, e: &Word, depth: usize) -> Result<Option<Word>, ClickError> {
        let Some(source) = e.source().and_then(address_pointer) else {
            return Ok(None);
        };
        let Some(captured) = program_value(self.input, &source) else {
            return Ok(None);
        };
        let Some(target) = captured.pointer() else {
            return Ok(None);
        };
        for (base, _, _) in self.alignments.clone() {
            if e == &base {
                continue;
            }
            let Some(pointer) = base.source().and_then(address_pointer) else {
                continue;
            };
            let Some(captured) = program_value(self.input, &pointer) else {
                continue;
            };
            let Some(p) = captured.pointer() else {
                continue;
            };
            if p.program_type() != target.program_type()
                || p.object_class().is_some_and(|c| {
                    !matches!(c, crate::kernel::effective_type::CAccessClass::Scalar(_))
                })
            {
                continue;
            }
            let Some(bytes) =
                crate::kernel::proof::arithmetic_special::constant_pointer_byte_difference(
                    target.address(),
                    p.address(),
                )
            else {
                continue;
            };
            let Some(element) = p
                .program_type()
                .pointee()
                .filter(|ty| ty.is_numeric_scalar() && ty.byte_width() <= 8)
            else {
                continue;
            };
            let width = i128::from(element.byte_width());
            if bytes == 0 || bytes % width != 0 {
                continue;
            }
            let Ok(index) = i32::try_from(bytes / width) else {
                continue;
            };
            let offset = E::Add(
                Box::new(pointer),
                Box::new(E::ProgramExpression(ProgramExpression::value(int32(
                    index as u32,
                )))),
            );
            // Compare the computed pointer with the captured target. A
            // returning path may have named that target simply `result`.
            let Some(value) = program_value(self.input, &offset) else {
                continue;
            };
            if !value
                .pointer()
                .is_some_and(|p| p.address() == target.address())
            {
                continue;
            }
            let expanded = Word::atom(e.value.clone(), address(offset));
            self.known(e.clone(), expanded.clone())?;
            return self.offset(&expanded, depth + 1);
        }
        Ok(None)
    }
    /// Open a computed C value only over the exact operands named by this
    /// plan. An opaque unmatched operand is a search miss; its existing
    /// source name remains valid. This constructs an ordinary reflexive
    /// identity, not a new read term or a different memory state.
    fn project_word(
        &self,
        word: crate::kernel::MachineOperandView<'_>,
        atoms: &[(crate::kernel::SharedMachineIntegerTerm, Word)],
        root: bool,
        depth: usize,
    ) -> Result<Option<Word>, ClickError> {
        self.charge(depth)?;
        if let Some(value) = word.uint64_constant() {
            return Ok(Some(number(value)));
        }
        if !root {
            let key = word.retain(MachineIntegerType::UInt64);
            if let Some((_, source)) = atoms.iter().find(|(value, _)| *value == key) {
                return Ok(Some(source.clone()));
            }
        }
        let Some((MachineIntegerType::UInt64, op, [a, b])) = word.binary() else {
            return Ok(None);
        };
        if !matches!(
            op,
            MachineBinaryOp::Add
                | MachineBinaryOp::Subtract
                | MachineBinaryOp::Multiply
                | MachineBinaryOp::BitwiseAnd
                | MachineBinaryOp::BitwiseOr
        ) {
            return Ok(None);
        }
        let (Some(a), Some(b)) = (
            self.project_word(a, atoms, false, depth + 1)?,
            self.project_word(b, atoms, false, depth + 1)?,
        ) else {
            return Ok(None);
        };
        Ok(Some(match op {
            MachineBinaryOp::Add => add(a, b),
            MachineBinaryOp::Subtract => sub(a, b),
            MachineBinaryOp::Multiply => Word::binary(op, a, b),
            MachineBinaryOp::BitwiseAnd => and(a, b),
            MachineBinaryOp::BitwiseOr => or(a, b),
            _ => unreachable!(),
        }))
    }
    // Retain the address as the base and put only modular arithmetic in its tag.
    fn split(&self, value: &Word) -> Option<(Word, Word)> {
        for (base, _, _) in &self.alignments {
            if value.same_value(base) {
                return Some((base.clone(), number(0)));
            }
            if let Form::Binary(MachineBinaryOp::Add, a, b) = &*value.form {
                if a.same_value(base) {
                    return Some((base.clone(), b.clone()));
                }
                if b.same_value(base) {
                    return Some((base.clone(), a.clone()));
                }
            }
        }
        None
    }
    /// Normalize `e`, keeping it as an atom when it is already being
    /// normalized further up this path. A self-referential alias such as
    /// `w == address(p) + (w & 1)` otherwise re-expands `w` every time a
    /// mask law hands `w & 1` back, and never terminates.
    fn normalize(&mut self, e: &Word, depth: usize) -> Result<Word, ClickError> {
        self.charge(depth)?;
        if self.normalizing.contains(e) {
            return Ok(e.clone());
        }
        self.normalizing.push(e.clone());
        let result = self.normalize_once(e, depth);
        self.normalizing.pop();
        result
    }
    fn normalize_once(&mut self, e: &Word, depth: usize) -> Result<Word, ClickError> {
        for i in 0..self.aliases.len() {
            if self.active_aliases.contains(&i) {
                continue;
            }
            let (from, to) = self.aliases[i].clone();
            if e == &from {
                self.active_aliases.insert(i);
                let result = self.normalize(&to, depth + 1);
                self.active_aliases.remove(&i);
                return result;
            }
        }
        // The local definitions retain their type. Do not reinterpret signed,
        // narrow or mathematical arithmetic as unsigned word arithmetic.
        if let Some(c) = e.constant() {
            return Ok(number(c));
        }
        if let Some(offset) = self.offset(e, depth)? {
            return Ok(offset);
        }
        if let Some(offset) = self.relative_offset(e, depth)? {
            return Ok(offset);
        }
        let word = e.operand();
        if !word.binary().is_some_and(|(ty, _, _)| ty == WORD) {
            return Ok(e.clone());
        }
        if e.source().is_some_and(named_word) {
            let mut atoms = Vec::new();
            for source in self
                .alignments
                .iter()
                .map(|(e, _, _)| e)
                .chain(self.aliases.iter().map(|(e, _)| e))
            {
                self.charge(0)?;
                atoms.push((source.operand().retain(WORD), source.clone()));
            }
            if let Some(expanded) = self.project_word(word, &atoms, true, depth + 1)? {
                self.known(e.clone(), expanded.clone())?;
                return self.normalize(&expanded, depth + 1);
            }
        }
        match &*e.form {
            Form::Cast(operand) => self.normalize(operand, depth + 1),
            Form::Binary(MachineBinaryOp::Add | MachineBinaryOp::Subtract, a, b) => {
                self.normalize_sum(e, a, b, depth)
            }
            Form::Binary(MachineBinaryOp::BitwiseAnd, a, b) => self.normalize_and(e, a, b, depth),
            Form::Binary(MachineBinaryOp::BitwiseOr, a, b) => self.normalize_or(a, b, depth),
            _ => Ok(e.clone()),
        }
    }
    fn normalize_sum(
        &mut self,
        e: &Word,
        a: &Word,
        b: &Word,
        depth: usize,
    ) -> Result<Word, ClickError> {
        let (a, b) = (self.normalize(a, depth + 1)?, self.normalize(b, depth + 1)?);
        let value = if matches!(&*e.form, Form::Binary(MachineBinaryOp::Add, ..)) {
            add(a.clone(), b.clone())
        } else {
            sub(a.clone(), b.clone())
        };
        if b.constant() == Some(0) {
            self.known(value, a.clone())?;
            return Ok(a);
        }
        if matches!(&*e.form, Form::Binary(MachineBinaryOp::Add, ..)) && a.constant() == Some(0) {
            self.known(value, b.clone())?;
            return Ok(b);
        }
        let form = if let Some((base, tag)) = self.split(&a) {
            Some((
                base,
                if matches!(&*e.form, Form::Binary(MachineBinaryOp::Add, ..)) {
                    add(tag, b.clone())
                } else {
                    sub(tag, b.clone())
                },
            ))
        } else if matches!(&*e.form, Form::Binary(MachineBinaryOp::Add, ..)) {
            self.split(&b)
                .map(|(base, tag)| (base, add(a.clone(), tag)))
        } else {
            None
        };
        if let Some((base, tag)) = form {
            let tag = self.normalize(&tag, depth + 1)?;
            let result = if tag.constant() == Some(0) {
                base
            } else {
                add(base, tag)
            };
            self.known(value, result.clone())?;
            Ok(result)
        } else {
            Ok(value)
        }
    }
    fn normalize_and(
        &mut self,
        e: &Word,
        a: &Word,
        b: &Word,
        depth: usize,
    ) -> Result<Word, ClickError> {
        // Source evaluation distributes a constant OR through a
        // literal mask before checking. Keep the proof in that same
        // shape, rather than emitting a rewrite of an erased subterm.
        if let Some(mask) = b.constant()
            && let Form::Binary(MachineBinaryOp::BitwiseOr, x, y) = &*a.form
        {
            for (value, bits) in [(x, y), (y, x)] {
                if let Some(bits) = bits.constant() {
                    let distributed = or(and(value.clone(), number(mask)), number(bits & mask));
                    self.law(
                        "uint64_and_or",
                        vec![value.clone(), number(bits), number(mask)],
                        vec![],
                        e.clone(),
                        distributed.clone(),
                    )?;
                    return self.normalize(&distributed, depth + 1);
                }
            }
        }
        let (a, b) = (self.normalize(a, depth + 1)?, self.normalize(b, depth + 1)?);
        let (inner, mask) = if let Some(m) = b.constant() {
            (a, m)
        } else if let Some(m) = a.constant() {
            self.law(
                "uint64_and_commute",
                vec![a.clone(), b.clone()],
                vec![],
                and(a.clone(), b.clone()),
                and(b.clone(), a),
            )?;
            (b, m)
        } else {
            return Ok(and(a, b));
        };
        self.mask(inner, mask, depth + 1)
    }
    fn normalize_or(&mut self, a: &Word, b: &Word, depth: usize) -> Result<Word, ClickError> {
        let (a, b) = (self.normalize(a, depth + 1)?, self.normalize(b, depth + 1)?);
        match self.rewrite_or(a, b)? {
            Rewritten::Done(e) => Ok(e),
            Rewritten::Again(e) => self.normalize(&e, depth + 1),
        }
    }
    /// One `|` rewrite of normalized operands. It does not recurse, so its
    /// large frame is gone before the result is normalized again.
    fn rewrite_or(&mut self, a: Word, b: Word) -> Result<Rewritten, ClickError> {
        if b.constant() == Some(0) {
            self.law(
                "uint64_or_zero",
                vec![a.clone()],
                vec![],
                or(a.clone(), b),
                a.clone(),
            )?;
            return Ok(Rewritten::Done(a));
        }
        if a.constant() == Some(0) {
            self.law(
                "uint64_or_commute",
                vec![a.clone(), b.clone()],
                vec![],
                or(a.clone(), b.clone()),
                or(b.clone(), a),
            )?;
            self.law(
                "uint64_or_zero",
                vec![b.clone()],
                vec![],
                or(b.clone(), number(0)),
                b.clone(),
            )?;
            return Ok(Rewritten::Done(b));
        }
        for (base, bits, commute) in [(a.clone(), b.clone(), false), (b.clone(), a.clone(), true)] {
            if let Form::Binary(MachineBinaryOp::BitwiseAnd, tag, mask) = &*bits.form
                && let Some(mask) = mask.constant()
                && let Some(fact) = self.aligned(&base, mask)?
            {
                if commute {
                    self.law(
                        "uint64_or_commute",
                        vec![a.clone(), b.clone()],
                        vec![],
                        or(a.clone(), b.clone()),
                        or(base.clone(), bits.clone()),
                    )?;
                }
                let result = add(base.clone(), bits.clone());
                self.law(
                    "uint64_or_masked",
                    vec![base, tag.clone(), number(mask)],
                    vec![fact],
                    or(if commute { b.clone() } else { a.clone() }, bits),
                    result.clone(),
                )?;
                return Ok(Rewritten::Done(result));
            }
            if let Some(bits_value) = bits.constant()
                && let Some((address, tag)) = self.split(&base)
            {
                let alignment = bits_value
                    .checked_add(1)
                    .and_then(|v| v.checked_next_power_of_two());
                if let Some(mask) = alignment.map(|v| v - 1)
                    && let Some(fact) = self.aligned(&address, mask)?
                {
                    if commute {
                        self.law(
                            "uint64_or_commute",
                            vec![a.clone(), b.clone()],
                            vec![],
                            or(a.clone(), b.clone()),
                            or(base.clone(), bits.clone()),
                        )?;
                    }
                    if tag.constant() == Some(0) {
                        let disjoint = if mask == bits_value {
                            Some(fact.clone())
                        } else {
                            self.aligned(&address, bits_value)?
                        };
                        if let Some(disjoint) = disjoint {
                            // An aligned address needs no addition before
                            // the OR. Apply the law to the base directly.
                            self.known(base.clone(), address.clone())?;
                            let result = add(address.clone(), bits.clone());
                            self.law(
                                "uint64_or_disjoint",
                                vec![address.clone(), bits.clone()],
                                vec![disjoint],
                                or(address, bits),
                                result.clone(),
                            )?;
                            return Ok(Rewritten::Done(result));
                        }
                    }
                    let sum = add(address.clone(), tag.clone());
                    self.known(base.clone(), sum.clone())?;
                    let result = add(address.clone(), or(tag.clone(), bits.clone()));
                    self.law(
                        "uint64_or_add_low",
                        vec![address, tag, bits.clone(), number(mask)],
                        vec![
                            eq(and(number(mask), add(number(mask), number(1))), number(0)),
                            fact,
                            eq(and(bits.clone(), number(mask)), bits.clone()),
                        ],
                        or(sum, bits),
                        result.clone(),
                    )?;
                    return Ok(Rewritten::Again(result));
                }
            }
        }
        Ok(Rewritten::Done(or(a, b)))
    }
    fn mask(&mut self, inner: Word, mask: u64, depth: usize) -> Result<Word, ClickError> {
        self.charge(depth)?;
        match self.rewrite_mask(inner, mask, depth)? {
            Rewritten::Done(e) => Ok(e),
            Rewritten::Again(e) => self.normalize(&e, depth + 1),
        }
    }
    /// One mask rewrite. Its result is normalized by `mask`, after this
    /// large frame is gone; only a mask of a strictly smaller tag recurses here.
    fn rewrite_mask(
        &mut self,
        inner: Word,
        mask: u64,
        depth: usize,
    ) -> Result<Rewritten, ClickError> {
        let original = and(inner.clone(), number(mask));
        if mask == 0 {
            self.law("uint64_and_zero", vec![inner], vec![], original, number(0))?;
            return Ok(Rewritten::Done(number(0)));
        }
        if let Some(fact) = self.aligned(&inner, mask)? {
            self.steps.push(Identity {
                claim: fact,
                law: None,
            });
            return Ok(Rewritten::Done(number(0)));
        }
        if let Form::Binary(MachineBinaryOp::BitwiseAnd, a, b) = &*inner.form
            && let Some(m) = b.constant()
        {
            let result = and(a.clone(), number(m & mask));
            self.law(
                "uint64_and_associate",
                vec![a.clone(), b.clone(), number(mask)],
                vec![],
                original,
                result.clone(),
            )?;
            return Ok(Rewritten::Again(result));
        }
        if let Form::Binary(MachineBinaryOp::BitwiseOr, a, b) = &*inner.form {
            let result = or(and(a.clone(), number(mask)), and(b.clone(), number(mask)));
            self.law(
                "uint64_and_or",
                vec![a.clone(), b.clone(), number(mask)],
                vec![],
                original,
                result.clone(),
            )?;
            return Ok(Rewritten::Again(result));
        }
        if let Form::Binary(MachineBinaryOp::Multiply, value, factor) = &*inner.form
            && mask & mask.wrapping_add(1) == 0
            && let Some(factor) = factor.constant()
            && factor & mask == 0
        {
            self.law(
                "uint64_mask_multiple",
                vec![value.clone(), number(factor), number(mask)],
                vec![
                    eq(and(number(mask), add(number(mask), number(1))), number(0)),
                    eq(and(number(factor), number(mask)), number(0)),
                ],
                original,
                number(0),
            )?;
            return Ok(Rewritten::Done(number(0)));
        }
        if let Some((base, tag)) = self.split(&inner) {
            let low = mask & mask.wrapping_add(1) == 0;
            let high = (!mask) & (!mask).wrapping_add(1) == 0;
            let alignment_mask = if low { mask } else { !mask };
            if (low || high)
                && let Some(fact) = self.aligned(&base, alignment_mask)?
            {
                if high && tag.constant() == Some(0) {
                    self.law(
                        "uint64_mask_keep",
                        vec![base.clone(), number(mask)],
                        vec![fact],
                        original,
                        base.clone(),
                    )?;
                    return Ok(Rewritten::Done(base));
                }
                let sum = add(base.clone(), tag.clone());
                self.known(inner, sum.clone())?;
                if high && !low {
                    let masked = self.mask(tag.clone(), mask, depth + 1)?;
                    if masked.constant() == Some(0) {
                        let guard = complement(mask);
                        self.law(
                            "uint64_mask_add_clear",
                            vec![base.clone(), tag.clone(), number(mask)],
                            vec![
                                eq(and(guard.clone(), add(guard, number(1))), number(0)),
                                fact.clone(),
                                eq(and(tag, number(mask)), number(0)),
                            ],
                            and(sum, number(mask)),
                            base.clone(),
                        )?;
                        return Ok(Rewritten::Done(base));
                    }
                }
                let result = if low {
                    and(tag.clone(), number(mask))
                } else {
                    add(base.clone(), and(tag.clone(), number(mask)))
                };
                let guard = if low { number(mask) } else { complement(mask) };
                self.law(
                    if low {
                        "uint64_mask_add_low"
                    } else {
                        "uint64_mask_add_high"
                    },
                    vec![base, tag, number(mask)],
                    vec![
                        eq(and(guard.clone(), add(guard, number(1))), number(0)),
                        fact,
                    ],
                    and(sum, number(mask)),
                    result.clone(),
                )?;
                return Ok(Rewritten::Again(result));
            }
        }
        Ok(Rewritten::Done(original))
    }
}
impl<'a> crate::surface::proof::ProofSearch<'a> {
    /// Name the allocation underlying an aligned pointer read before using
    /// the intrinsic alignment of its concrete address.
    pub(in crate::surface::proof) fn try_recorded_allocation_alignment(
        input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_recorded_allocation_alignment");
        let Some(Proposition::ConditionIs(condition, _)) = input.goal() else {
            return Ok(None);
        };
        let Some((pointer, _)) =
            crate::kernel::proof::arithmetic_special::checked_pointer_alignment(condition)
        else {
            return Ok(None);
        };
        let Some(storage) = input
            .facts()
            .assumptions()
            .alignment_storage_address(pointer)
        else {
            return Ok(None);
        };
        let Some(region) = input
            .premise_fixed_state_view()
            .and_then(|view| view.fixed_state.recorded_states.allocation_result(&storage))
        else {
            return Ok(None);
        };
        let goal_spelling = input.goal_spelling();
        let Some(SyntaxProposition::Comparison { left, right, .. }) = goal_spelling.as_ref() else {
            return Ok(None);
        };
        let Some(pointer_source) = [left, right].into_iter().find_map(|expression| {
            let (word, _) = alignment_mask(expression)?;
            address_pointer(&word)
        }) else {
            return Ok(None);
        };
        let equality = SyntaxProposition::Comparison {
            left: pointer_source,
            operator: ComparisonOperator::Equal,
            right: E::RegionAllocation(region),
        };
        let equality = CitedPremise {
            kernel: Proposition::condition_is(
                StoredConditionTerm::address_equal(pointer, &storage),
                true,
            ),
            spelling: equality,
        };
        let Some(rewritten) =
            attempt::candidate_outcome(input.driver().apply_cited_rewrite(&equality))?
        else {
            return Ok(None);
        };
        attempt::candidate_outcome(rewritten.driver().apply_step(ProofStep::CloseByFact))
    }

    pub(in crate::surface::proof) fn try_address_words_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_address_words_using");
        if let Some(goal @ Proposition::ConditionIs(condition, _)) = input.goal()
            && crate::kernel::proof::arithmetic_special::checked_pointer_alignment(condition)
                .is_some()
        {
            let mut selected = Vec::new();
            for premise in premises {
                let premise = premise.kernel.clone();
                if !input.facts().listed_premise_available(&premise, &[], false) {
                    return Ok(None);
                }
                selected.push(premise);
            }
            let facts = crate::kernel::proof::PureFactStore::from_ordered(&selected);
            if crate::kernel::proof::arithmetic_special::known_pointer_alignment(
                goal,
                facts.assumptions(),
            ) {
                return input.driver().apply_step(ProofStep::CloseByFact).map(Some);
            }
        }
        let is_wide_word = |field: &crate::kernel::StoredConditionTerm| {
            crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
                field.producer_view(),
            )
            .is_some_and(|view| view.format.bits() == 64)
        };
        if !matches!(input.goal(), Some(Proposition::ConditionIs(field, _)) if is_wide_word(field))
        {
            return Ok(None);
        }
        let goal_spelling = input.goal_spelling();
        let Some(SyntaxProposition::Comparison {
            left,
            right,
            operator,
        }) = goal_spelling.as_ref()
        else {
            return Ok(None);
        };
        // A side may observe a word as `to_integer(w)`, also at a selected
        // point, `at(p, to_integer(w))`. The 64-bit comparison reads the word
        // itself, `w` or `at(p, w)`.
        let observe_word = |e: &E| -> E {
            let word = match e {
                E::Call { name, arguments } if name == "to_integer" => match arguments.as_slice() {
                    [operand] => Some(operand.clone()),
                    _ => None,
                },
                E::At {
                    selector,
                    expression,
                } => match expression.as_ref() {
                    E::Call { name, arguments } if name == "to_integer" => {
                        match arguments.as_slice() {
                            [operand] => Some(E::At {
                                selector: selector.clone(),
                                expression: Box::new(operand.clone()),
                            }),
                            _ => None,
                        }
                    }
                    _ => None,
                },
                _ => None,
            };
            let is_word = |word: &E| {
                program_value(input, word).is_some_and(|value| {
                    matches!(
                        value.retained().numeric_value().value().written_machine(),
                        Some((MachineIntegerType::UInt64, _))
                    )
                })
            };
            // A `uint64` cast of a word that is already `uint64` restates
            // its type: `to_integer((w as uint64))` observes `w`.
            let uncast = |word: E| match word {
                E::CUnary {
                    operand,
                    op:
                        CUnaryOp::Cast(CastShape {
                            target_type: ProgramType::UInt64,
                            ..
                        }),
                } if is_word(&operand) => *operand,
                E::At {
                    selector,
                    expression,
                } => match *expression {
                    E::CUnary {
                        operand,
                        op:
                            CUnaryOp::Cast(CastShape {
                                target_type: ProgramType::UInt64,
                                ..
                            }),
                    } if is_word(&operand) => E::At {
                        selector,
                        expression: operand,
                    },
                    expression => E::At {
                        selector,
                        expression: Box::new(expression),
                    },
                },
                word => word,
            };
            word.filter(is_word)
                .map(uncast)
                .unwrap_or_else(|| e.clone())
        };
        let (left, right) = (observe_word(left), observe_word(right));
        let (left, right) = (&left, &right);
        let mut words = Words::new(input);
        for premise in premises {
            let k = premise.kernel.clone();
            if !input.facts().listed_premise_available(&k, &[], false) {
                return Ok(None);
            }
            if let SyntaxProposition::Comparison {
                left,
                operator: ComparisonOperator::Equal,
                right,
            } = surface_comparison_with_anchored_operands(&premise.spelling)
                && words.read(&right, 0)?.and_then(|word| word.constant()) == Some(0)
                && let Some((base, mask)) = alignment_mask(&left)
                && let Some(mask) = words.read(mask, 0)?.and_then(|word| word.constant())
                && let Some(base) = words.read(&base, 0)?
            {
                words.alignments.push((base, mask, premise.clone()));
            }
        }
        if words.alignments.is_empty() {
            return Ok(None);
        }
        for premise in premises {
            let kernel = premise.kernel.clone();
            if !matches!(&kernel, Proposition::ConditionIs(field, true) if is_wide_word(field)) {
                continue;
            }
            if let SyntaxProposition::Comparison {
                left,
                operator: ComparisonOperator::Equal,
                right,
            } = &premise.spelling
            {
                let (name, value) = if named_word(left) {
                    (left, right)
                } else if named_word(right) {
                    (right, left)
                } else {
                    continue;
                };
                if let (Some(name), Some(value)) = (words.read(name, 0)?, words.read(value, 0)?) {
                    words.aliases.push((name, value));
                }
            }
        }
        let (Some(original_left), Some(original_right)) =
            (words.read(left, 0)?, words.read(right, 0)?)
        else {
            return Ok(None);
        };
        let a = words.normalize(&original_left, 0)?;
        let b = words.normalize(&original_right, 0)?;
        let distinct_tags = if *operator == ComparisonOperator::NotEqual {
            match (words.split(&a), words.split(&b)) {
                (Some((base, x)), Some((other, y)))
                    if base == other
                        && x.constant().zip(y.constant()).is_some_and(|(x, y)| x != y) =>
                {
                    Some((base, x, y))
                }
                _ => None,
            }
        } else {
            None
        };
        let final_computes = a
            .comparison(*operator, &b)
            .as_ref()
            .is_some_and(crate::kernel::proof::fact_reasoning::computes_leaf);
        if !final_computes && distinct_tags.is_none() {
            return Ok(None);
        }
        let mut proof = input.clone();
        for step in words.steps {
            if proof.focused_discharged() {
                return Ok(Some(proof));
            }
            proof = super::super::without_implicit_solve(|| {
                prove_generated_claim(&proof, step.claim, step.law)
            })?
            .0;
        }
        if proof.focused_discharged() {
            return Ok(Some(proof));
        }
        // These are the two final substitutions. Keep the citation
        // produced by each proof through its immediately following rewrite.
        for (source, original, normal) in [(left, original_left, a), (right, original_right, b)] {
            if !same_word(source, &normal.spelling()) {
                proof = super::super::without_implicit_solve(|| {
                    let (joined, equality) =
                        prove_generated_claim(&proof, eq(original, normal), None)?;
                    if joined.focused_discharged() {
                        return Ok(joined);
                    }
                    joined.driver().apply_cited_rewrite(&equality)
                })?;
                if proof.focused_discharged() {
                    return Ok(Some(proof));
                }
            }
        }
        if let Some((base, x, y)) = distinct_tags {
            let distinct = x.relation(ComparisonOperator::NotEqual, &y);
            proof = super::super::without_implicit_solve(|| {
                let (joined, bound) = prove_generated_claim(&proof, distinct, None)?;
                if joined.focused_discharged() {
                    return Ok(joined);
                }
                joined.driver().apply_cited_planned_theorem(
                    TheoremApplication {
                        name: "click::integer::uint64_add_distinct".into(),
                        arguments: vec![base.spelling(), x.spelling(), y.spelling()].into(),
                    },
                    &[bound],
                )
            })?;
            if proof.focused_discharged() {
                return Ok(Some(proof));
            }
        }

        // Transport the identities above through the goal, then calculate the
        // remaining modular affine equality (including distinct constant tags).
        Ok(proof.driver().apply_step(ProofStep::CloseByFact).ok())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn generated_word_laws_replay_the_same_native_comparisons() {
        native_observation_tests::with_goal(
            "theorem word(x: uint64) { ensures x <= 5u64; }",
            |proof, _| {
                let Some(SyntaxProposition::Comparison { left, .. }) = proof.goal_spelling() else {
                    panic!("expected a word comparison");
                };
                let word = Words::new(proof).read(&left, 0).unwrap().unwrap();
                let one = number(1);
                let sum = add(word.clone(), one.clone());
                let product = Word::binary(MachineBinaryOp::Multiply, sum.clone(), number(8));
                let masked = and(or(word.clone(), one.clone()), complement(3));
                let claims = [
                    eq(sub(sum, one), word),
                    eq(add(number(2), number(3)), number(5)),
                    eq(sub(number(0), number(1)), number(u64::MAX)),
                    eq(and(product, number(7)), number(0)),
                    eq(and(masked, number(3)), number(0)),
                    number(0).relation(ComparisonOperator::NotEqual, &number(u64::MAX)),
                    number(u64::MAX).relation(ComparisonOperator::GreaterThan, &number(0)),
                    number(2).relation(ComparisonOperator::LessEqual, &number(3)),
                ];
                for claim in claims {
                    let written = proof
                        .lower_surface_goal(&claim.spelling, "word law replay")
                        .unwrap();
                    assert_eq!(claim.kernel, written, "{:?}", claim.spelling);
                }
            },
        );
    }

    #[test]
    fn final_word_rewrite_ignores_only_a_redundant_word_cast() {
        let sum = add(number(1), number(2)).spelling();
        let mut cast = cast_word(sum.clone());
        assert!(same_word(&cast, &sum));
        assert!(!same_word(&cast, &add(number(1), number(3)).spelling()));
        let E::CUnary {
            op: CUnaryOp::Cast(shape),
            ..
        } = &mut cast
        else {
            unreachable!()
        };
        shape.target_type = ProgramType::UInt32;
        assert!(!same_word(&cast, &sum));
    }

    #[test]
    fn unsigned_word_law_declarations_match_an_independent_modular_oracle() {
        fn value(e: &E, values: &BTreeMap<String, u64>) -> u64 {
            match e {
                E::Binding(name)
                | E::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::BindingName::Named(name),
                )) => values[name],
                E::IntegerLiteral(n) => n.parse().unwrap(),
                E::ProgramExpression(ProgramExpression::Value(n)) => n
                    .machine_word(MachineIntegerType::UInt64)
                    .and_then(|word| word.uint64_constant())
                    .unwrap(),
                E::Call { name, arguments } if name == "to_integer" => value(&arguments[0], values),
                E::CUnary {
                    operand,
                    op:
                        CUnaryOp::Cast(CastShape {
                            target_type: ProgramType::UInt64,
                            ..
                        }),
                } => value(operand, values),
                E::Add(a, b) => value(a, values).wrapping_add(value(b, values)),
                E::Subtract(a, b) => value(a, values).wrapping_sub(value(b, values)),
                E::Multiply(a, b) => value(a, values).wrapping_mul(value(b, values)),
                E::BitwiseAnd(a, b) => value(a, values) & value(b, values),
                E::BitwiseOr(a, b) => value(a, values) | value(b, values),
                E::BitwiseNot(a) => !value(a, values),
                E::Divide(a, b) => value(a, values) / value(b, values),
                E::Remainder(a, b) => value(a, values) % value(b, values),
                _ => panic!("unexpected word-law expression: {e:?}"),
            }
        }
        fn integer(e: &E, values: &BTreeMap<String, u64>) -> BigInt {
            match e {
                E::Call { name, arguments } if name == "to_integer" => {
                    BigInt::from(value(&arguments[0], values))
                }
                E::Add(a, b) => integer(a, values) + integer(b, values),
                E::Multiply(a, b) => integer(a, values) * integer(b, values),
                _ => BigInt::from(value(e, values)),
            }
        }
        fn holds(p: &SyntaxProposition, values: &BTreeMap<String, u64>) -> bool {
            let SyntaxProposition::Comparison {
                left,
                operator,
                right,
            } = p
            else {
                panic!("unexpected word-law proposition: {p:?}")
            };
            let (a, b) = (integer(left, values), integer(right, values));
            match operator {
                ComparisonOperator::Equal => a == b,
                ComparisonOperator::NotEqual => a != b,
                _ => panic!("unexpected word-law relation"),
            }
        }
        let library = crate::surface::standard_library_theorem_definitions().unwrap();
        let samples = [
            0,
            1,
            2,
            3,
            4,
            7,
            8,
            15,
            16,
            u64::MAX,
            u64::MAX - 1,
            u64::MAX - 3,
            1 << 63,
        ];
        for name in [
            "uint64_and_commute",
            "uint64_and_associate",
            "uint64_or_commute",
            "uint64_and_or",
            "uint64_and_zero",
            "uint64_or_zero",
            "uint64_or_disjoint",
            "uint64_mask_add_low",
            "uint64_mask_add_high",
            "uint64_or_add_low",
            "uint64_mask_multiple",
            "uint64_mask_keep",
            "uint64_mask_add_clear",
            "uint64_add_distinct",
            "uint64_add_subtract_cancel",
            "uint64_mask_subset",
            "uint64_or_masked",
            "uint64_and_bits",
            "uint64_or_bits",
        ] {
            let law = library
                .iter()
                .find(|law| law.name() == format!("click::integer::{name}"))
                .unwrap();
            let mut applicable = 0;
            for mut index in 0..samples.len().pow(law.parameters().len() as u32) {
                let values = law
                    .parameters()
                    .iter()
                    .map(|p| {
                        let n = samples[index % samples.len()];
                        index /= samples.len();
                        (p.name().to_owned(), n)
                    })
                    .collect();
                if law.requires().iter().all(|r| {
                    let Requirement::Proposition(p) = r else {
                        panic!("resource word-law requirement")
                    };
                    holds(p, &values)
                }) {
                    applicable += 1;
                    for ensure in law.ensures() {
                        let Ensure::Proposition(p) = ensure.ensure() else {
                            panic!("resource word-law conclusion")
                        };
                        assert!(holds(p, &values), "{name}: {values:?}");
                    }
                }
            }
            assert!(applicable > 0, "vacuous word-law oracle: {name}");
        }
    }

    /// The shift axioms restate C's unsigned shifts: check each against the
    /// native shift for sampled words and every count the law admits.
    #[test]
    fn unsigned_shift_axioms_match_native_shifts() {
        fn binding(e: &E) -> Option<&str> {
            match e {
                E::Binding(name)
                | E::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::BindingName::Named(name),
                )) => Some(name),
                _ => None,
            }
        }
        fn integer(e: &E, x: u64, k: u32, bits: u32) -> BigInt {
            let word = |n: u64| if bits == 64 { n } else { n & 0xffff_ffff };
            let operands = |a: &E, b: &E| {
                assert_eq!(binding(a), Some("x"), "{a:?}");
                assert_eq!(binding(b), Some("k"), "{b:?}");
            };
            match e {
                e if binding(e) == Some("x") => BigInt::from(x),
                e if binding(e) == Some("k") => BigInt::from(k),
                E::IntegerLiteral(n) => n.parse().unwrap(),
                E::IntegerContext(inner) => integer(inner, x, k, bits),
                E::ShiftLeft(a, b) => {
                    operands(a, b);
                    BigInt::from(word(x << k))
                }
                E::ShiftRight(a, b) => {
                    operands(a, b);
                    BigInt::from(x >> k)
                }
                E::Multiply(a, b) => integer(a, x, k, bits) * integer(b, x, k, bits),
                E::Call { name, arguments } => {
                    let argument = |i: usize| integer(&arguments[i], x, k, bits);
                    match name.as_str() {
                        "to_integer" => argument(0),
                        "truncating_quotient" => argument(0) / argument(1),
                        "truncating_remainder" => argument(0) % argument(1),
                        "click::integer::power_of_two" => {
                            BigInt::from(2).pow(u32::try_from(argument(0)).unwrap())
                        }
                        _ => panic!("unexpected shift-law call: {name}"),
                    }
                }
                _ => panic!("unexpected shift-law expression: {e:?}"),
            }
        }
        fn holds(p: &SyntaxProposition, x: u64, k: u32, bits: u32) -> bool {
            match p {
                SyntaxProposition::And(a, b) => holds(a, x, k, bits) && holds(b, x, k, bits),
                SyntaxProposition::Comparison {
                    left,
                    operator,
                    right,
                } => {
                    let (a, b) = (integer(left, x, k, bits), integer(right, x, k, bits));
                    match operator {
                        ComparisonOperator::Equal => a == b,
                        ComparisonOperator::LessThan => a < b,
                        ComparisonOperator::LessEqual => a <= b,
                        _ => panic!("unexpected shift-law relation"),
                    }
                }
                _ => panic!("unexpected shift-law proposition: {p:?}"),
            }
        }
        let library = crate::surface::standard_library_theorem_definitions().unwrap();
        for (name, bits) in [
            ("uint32_shift_left_bits", 32),
            ("uint32_shift_right_bits", 32),
            ("uint64_shift_left_bits", 64),
            ("uint64_shift_right_bits", 64),
        ] {
            let law = library
                .iter()
                .find(|law| law.name() == format!("click::integer::{name}"))
                .unwrap();
            let mask = if bits == 64 { u64::MAX } else { 0xffff_ffff };
            for x in [0, 1, 2, 3, 0x3ff, 0x8000_0001, u64::MAX, 1 << 63] {
                let x = x & mask;
                for k in 0..bits + 2 {
                    let admitted = law.requires().iter().all(|r| {
                        let Requirement::Proposition(p) = r else {
                            panic!("resource shift-law requirement")
                        };
                        holds(p, x, k, bits)
                    });
                    assert_eq!(admitted, k < bits, "{name}: count {k}");
                    if admitted {
                        for ensure in law.ensures() {
                            let Ensure::Proposition(p) = ensure.ensure() else {
                                panic!("resource shift-law conclusion")
                            };
                            assert!(holds(p, x, k, bits), "{name}: x {x} count {k}");
                        }
                    }
                }
            }
        }
    }

    /// The implicit tail of a tag round trip can reach address words with a
    /// side observed at a point, `at(function.entry, to_integer(w))`. That
    /// side is not a program value: the closer reads its word or misses, and
    /// the search never fails with an evaluation error.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.1 s, verifies a whole tag round trip contract"]
    fn a_point_observed_word_never_fails_the_search_evaluation() {
        let c = "struct node { int32 value; unsigned long word; };
int32 tag_round_trip(struct node* node, struct node* next) {
    unsigned long word = (unsigned long)next + 1;
    struct node* back = (struct node*)(word & ~3);
    node->word = word | 2;
    if ((word & 3) == 1) { return back->value; }
    return 0;
}";
        let click = r#"verifying "t.c";
int32 tag_round_trip(struct node* node, struct node* next) {
    requires node != 0;
    requires next != 0;
    requires aligned(next, 8);
    owns node->word;
    views next->value;
    ensures result == next->value;
    ensures node->word == address(next) + 3;
}"#;
        if let Err(error) = crate::surface::verify_c_sources(click, &[("t.c", c)]) {
            let error = format!("{error:?}");
            assert!(!error.contains("could not evaluate"), "{error}");
        }
    }

    #[test]
    fn nested_widened_match_in_wide_operation_is_refused_without_panicking() {
        let click = r#"
spec enum Color { Red, Black }

theorem nested_masked_color_bit(a: uint64, c: Color) {
    ensures ((a + (match c { Color::Red => 0, Color::Black => 1, })) & 1u64)
        == (match c { Color::Red => 0, Color::Black => 1, }) by {
        close();
    }
}
"#;
        let error = crate::surface::verify_c_sources(click, &[])
            .expect_err("nested widened match in a 64-bit operation must be refused by name");
        assert!(
            error
                .message()
                .contains("a `match` widened inside a 64-bit operation is not supported yet"),
            "{}",
            error.message()
        );

        let search_click = r#"
spec enum Color { Red, Black }

theorem nested_masked_color_bit_search(a: uint64, b: uint64, c: Color) {
    requires (a & 7u64) == 0u64;
    ensures ((a + (match c { Color::Red => 0, Color::Black => 1, })) & 1u64) == b by {
        close();
    }
}
"#;
        let search_error = crate::surface::verify_c_sources(search_click, &[])
            .expect_err("false equality must still fail");
        assert!(
            search_error.message().contains("`close()` failed"),
            "address_words must decline rather than abort search: {}",
            search_error.message()
        );
    }
}
