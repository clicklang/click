//! Borrow one layer of a term, including the scope on each incoming edge.
//! The head carries the parameters that survive a change of operands. Exact
//! inputs with their own storage and evidence have named adapters. In
//! particular, an empty slice of expression roots does not imply a constant.
use super::*;
mod bindings;
mod walk;
use crate::kernel::KernelAddressOffset as Offset;
use KernelTermNode as K;
pub(in crate::kernel) use bindings::{BindingChange, ScopedNames};
pub(in crate::kernel) use walk::{Operation, Step, Visits, WalkError, WalkResult};

#[derive(Clone, Copy)]
pub(in crate::kernel) struct Layer<'a> {
    pub head: Head<'a>,
    pub children: &'a [KernelTerm],
}

/// These inputs need their owner's rules. A pointer producer exposes its
/// written inputs as well, but a change also needs a new checked payload.
#[derive(Clone, Copy)]
pub(in crate::kernel) enum Payload<'a> {
    ApplicationCount(&'a SharedPureApplication),
    Read(Read<'a>),
    Pointer(&'a SharedPointer, PointerSource<'a>),
    PointerEquality(&'a [SharedPointer; 2]),
    Address(&'a SharedAddress),
    AddressEquality(&'a [SharedAddress; 2]),
    OffsetEquality(&'a [SharedAddressOffset; 2]),
    WrittenWord,
    ImportedScalar,
    Observation,
    Descriptor,
}

/// A producer's written inputs must agree with the complete pointer.
/// Only its owner can attach new access evidence or form a different
/// address. The traversal never substitutes a producer independently.
#[derive(Clone, Copy)]
pub(in crate::kernel) enum PointerSource<'a> {
    Value,
    Call(&'a KernelTerm),
    Arithmetic {
        operation: MachineBinaryOp,
        byte_width: u32,
        operands: &'a [KernelTerm; 2],
    },
    Read {
        point: &'a ProgramPoint,
        address: &'a SharedAddress,
    },
}

/// The selected cell is an input. Its point is a retained coordinate, never
/// a child to traverse. Keep the form so a scalar owner can preserve the
/// supplied slot when a descriptor happens to name the same cell.
#[derive(Clone, Copy)]
pub(in crate::kernel) enum Read<'a> {
    Integer(IntegerReadForm<'a>),
    Algebraic(&'a KernelMemoryRead),
    Float(&'a KernelMemoryRead),
}

impl<'a> Read<'a> {
    pub(in crate::kernel) fn parts(
        self,
        ty: &KernelType,
    ) -> (&'a ProgramPoint, &'a SharedAddress, LoadKind) {
        match self {
            Self::Integer(IntegerReadForm::Slot(read, _)) => {
                let (point, address, kind) = read.written_read_parts();
                (point, address.shared(), kind)
            }
            Self::Integer(IntegerReadForm::Descriptor {
                point,
                address,
                kind,
            }) => (point, address, kind),
            Self::Algebraic(read) => {
                let KernelType::Algebraic(domain) = ty else {
                    unreachable!("algebraic read")
                };
                let (point, address) = read.parts();
                (point, address, LoadKind::of_algebraic(domain))
            }
            Self::Float(read) => {
                let KernelType::Program(ty) = ty else {
                    unreachable!("float read")
                };
                let (point, address) = read.parts();
                (
                    point,
                    address,
                    KernelFloatType::from_program_type(*ty)
                        .expect("float read")
                        .load_kind(),
                )
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(in crate::kernel) enum Head<'a> {
    Atom,
    Variable(Variable),
    Input(Payload<'a>),
    Fold(&'a KernelFold),
    Match(&'a KernelMatch),
    Constructor(&'a KernelConstructor),
    Package(&'a PackageOperation),
    Call(&'a str),
    Words(&'a str),
    FloatCall(&'a KernelFloatCall),
    AlgebraicCall(&'a KernelAlgebraicCall),
    If,
    Parameter,
    Array(&'a Option<ProgramPoint>),
    ObservedPointer,
    Integer(KernelIntegerOperator),
    Observe(MachineIntegerType),
    IntegerToMachine(MachineIntegerType),
    BooleanToMachine(MachineIntegerType),
    MachineBinary(MachineIntegerType, MachineBinaryOp),
    MachineUnary(MachineIntegerType, MachineUnaryOp),
    MachineCast(MachineCastSpelling, MachineIntegerType, MachineIntegerType),
    FloatNegate,
    FloatBinary(FloatBinaryOperator),
    FloatConvert(ProgramType, ProgramType),
    FloatCompare(KernelFloatType, ComparisonOperator),
    FloatIdentity(KernelFloatType),
    FloatClassify(KernelFloatType, FloatClassification),
    BoolEqual,
    AlgebraicEqual,
    PointerTermEqual,
    IntegerCompare(IntegerComparisonOperator),
    BoolCompare(MachineIntegerType, CompareRelation),
    BoolOverflow(MachineIntegerType, OverflowOperation),
}

impl KernelTermNode {
    pub(in crate::kernel) fn layer(&self) -> Layer<'_> {
        use Head as H;
        use Payload as P;
        use std::slice::from_ref as one;
        let (head, children): (_, &[KernelTerm]) = match self {
            K::TypeValue(_)
            | K::ThreadHandle(_)
            | K::BoolLiteral(_)
            | K::IntegerLiteral(_)
            | K::MachineLiteral(_)
            | K::FloatLiteral { .. } => (H::Atom, &[]),
            K::Variable(name) => (H::Variable(*name), &[]),
            K::Fold(fold) => (H::Fold(fold), &fold.arguments),
            K::Match(m) => (H::Match(m), &m.arguments),
            K::Constructor(c) => (H::Constructor(c), &c.fields),
            K::Package { operation, operand } => (H::Package(operation), one(operand)),
            K::Call { name, arguments } => (H::Call(name), arguments),
            K::MachineWordCall { name, arguments } => (H::Words(name), arguments),
            K::FloatCall(c) => (H::FloatCall(c), &c.arguments),
            K::AlgebraicCall(c) => (H::AlgebraicCall(c), &c.arguments),
            K::If { arguments } => (H::If, arguments),
            K::ProgramParameter { operand } => (H::Parameter, one(operand)),
            K::ArrayReference { point, pointer } => (H::Array(point), one(pointer)),
            K::ObservedPointer(p) => (H::ObservedPointer, one(p.source())),
            K::IntegerOperation {
                operator,
                arguments,
            } => (H::Integer(*operator), arguments),
            K::MachineObservation { format, operand } => (H::Observe(*format), one(operand)),
            K::IntegerToMachine {
                destination,
                operand,
            } => (H::IntegerToMachine(*destination), one(operand)),
            K::BoolCast {
                destination,
                operand,
            } => (H::BooleanToMachine(*destination), one(operand)),
            K::MachineBinary {
                format,
                operator,
                arguments,
            } => (H::MachineBinary(*format, *operator), arguments),
            K::MachineUnary {
                format,
                operator,
                operand,
            } => (H::MachineUnary(*format, *operator), one(operand)),
            K::MachineCast {
                encoding,
                source,
                destination,
                operand,
            } => (
                H::MachineCast(*encoding, *source, *destination),
                one(operand),
            ),
            K::FloatNegate { operand } => (H::FloatNegate, one(operand)),
            K::FloatBinary {
                operator,
                arguments,
            } => (H::FloatBinary(*operator), arguments),
            K::FloatConvert {
                source,
                destination,
                operand,
            } => (H::FloatConvert(*source, *destination), one(operand)),
            K::FloatCompare {
                format,
                operator,
                arguments,
            } => (H::FloatCompare(*format, *operator), arguments),
            K::FloatIdentity { format, arguments } => (H::FloatIdentity(*format), arguments),
            K::FloatClassify {
                format,
                classification,
                operand,
            } => (H::FloatClassify(*format, *classification), one(operand)),
            K::BoolEqual { arguments } => (H::BoolEqual, arguments),
            K::AlgebraicEqual { arguments } => (H::AlgebraicEqual, arguments),
            K::PointerTermEqual { arguments } => (H::PointerTermEqual, arguments),
            K::IntegerCompare {
                operator,
                arguments,
            } => (H::IntegerCompare(*operator), arguments),
            K::BoolCompare {
                format,
                relation,
                arguments,
            } => (H::BoolCompare(*format, *relation), arguments),
            K::BoolOverflow {
                format,
                operation,
                arguments,
            } => (H::BoolOverflow(*format, *operation), arguments),
            K::ApplicationCount(count) => (H::Input(P::ApplicationCount(&count.application)), &[]),
            K::AlgebraicRead(read) => (H::Input(P::Read(Read::Algebraic(read))), &[]),
            K::FloatRead(read) => (H::Input(P::Read(Read::Float(read))), &[]),
            K::MemoryLoad { .. } | K::WrittenMachine(_) | K::ImportedScalar(_) => {
                let payload = match self.integer_read_form() {
                    Some(read) => P::Read(Read::Integer(read)),
                    None if matches!(self, K::ImportedScalar(_)) => P::ImportedScalar,
                    None => P::WrittenWord,
                };
                (H::Input(payload), &[])
            }
            K::Pointer(value) => (H::Input(P::Pointer(value, PointerSource::Value)), &[]),
            K::PointerCall { call, value } => (
                H::Input(P::Pointer(value, PointerSource::Call(call))),
                one(call),
            ),
            K::PointerArithmetic {
                operation,
                byte_width,
                operands,
                value,
            } => (
                H::Input(P::Pointer(
                    value,
                    PointerSource::Arithmetic {
                        operation: *operation,
                        byte_width: *byte_width,
                        operands,
                    },
                )),
                operands,
            ),
            K::PointerRead {
                value,
                point,
                address,
            } => (
                H::Input(P::Pointer(value, PointerSource::Read { point, address })),
                &[],
            ),
            K::PointerEqual(pair) => (H::Input(P::PointerEquality(pair.arguments())), &[]),
            K::IntegerAddress { address, .. } => (H::Input(P::Address(address)), &[]),
            K::AddressEqual { arguments, .. } => (H::Input(P::AddressEquality(arguments)), &[]),
            K::AddressOffsetEqual { arguments } => (H::Input(P::OffsetEquality(arguments)), &[]),
            K::MachineObservationInput { .. } => (H::Input(P::Observation), &[]),
            K::CallArgument(_) | K::NativeDescriptor(_) | K::ObservedArgument(_) => {
                (H::Input(P::Descriptor), &[])
            }
        };
        Layer { head, children }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BindingCarrier {
    Program,
    Integer,
    Algebraic,
}

pub(in crate::kernel) type Declaration = (Variable, KernelType);

// A change of machine interpretation preserves the variable's binder.
// Mathematical and algebraic names can reuse the same variable number.
pub(in crate::kernel) fn carrier(ty: &KernelType) -> BindingCarrier {
    match ty {
        KernelType::Integer => BindingCarrier::Integer,
        KernelType::Algebraic(_) => BindingCarrier::Algebraic,
        KernelType::Program(_) | KernelType::Bool => BindingCarrier::Program,
        KernelType::ArrayRef(_) | KernelType::Sequence(_) => unreachable!("binder sort"),
    }
}

pub(in crate::kernel) fn declaration(term: &KernelTerm) -> Option<Declaration> {
    let var = match term.node() {
        K::ProgramParameter { operand } => operand,
        _ => term,
    };
    let name = match var.node() {
        K::Variable(name) => *name,
        K::Pointer(value) => pointer_declaration_name(value)?,
        K::If { .. } if var.ty() == &KernelType::Bool => *BooleanOperandView::Shared(var)
            .converted_integer()?
            .1
            .variable()?,
        _ => return None,
    };
    Some((name, var.ty().clone()))
}

/// Called on a selected declaration. A C bool field can bind a word
/// through its nonzero test. Rename that word, preserving its observation
/// and the comparison. Program parameters retain their algebraic carrier.
pub(in crate::kernel) fn renamed_declaration(
    term: &KernelTerm,
    name: Variable,
) -> Option<KernelTerm> {
    if let K::Pointer(value) = term.node() {
        let renamed = value.written_view()?.renamed_binding(name);
        return Some(KernelTerm::shared_pointer_value(renamed.into_shared()));
    }
    if let K::If {
        arguments: [guard, yes, no],
    } = term.node()
    {
        let [input, zero] = guard.children() else {
            return None;
        };
        let renamed = KernelTerm::try_variable(input.ty().clone(), name)?;
        let guard = guard.rebuild(vec![renamed, zero.clone()])?;
        return term.rebuild(vec![guard, yes.clone(), no.clone()]);
    }
    KernelTerm::try_variable(term.ty().clone(), name)
}

/// A value can be represented by just its bound name in a graph template
/// only when no additional access evidence needs to be retained.
pub(in crate::kernel) fn plain_pointer_name(value: &SharedPointer) -> Option<Variable> {
    if value.node().qualifiers.is_some() {
        return None;
    }
    pointer_declaration_name(value)
}

/// A datatype can declare a pointer to a specific C object class. Its
/// annotation belongs to the declaration and survives renaming. A member
/// cast, displacement, different owner or independent count is an expression.
pub(in crate::kernel) fn pointer_declaration_name(value: &SharedPointer) -> Option<Variable> {
    use crate::kernel::KernelArrayObject as Array;
    let p = value.node();
    if p.qualifiers
        .as_ref()
        .is_some_and(|q| q.member_cast.is_some())
        || !matches!(p.address.offset().node(), Offset::Constant(0))
    {
        return None;
    }
    match p.address.atom() {
        AddressBase::Symbolic(name)
            if p.provenance == p.address
                && matches!(&p.array, Array::Opaque(Some(owner)) if owner == &p.address) =>
        {
            match value.element_count_root() {
                None if !p.program_type.is_slice_pointer() => Some(*name),
                Some(count)
                    if p.program_type.is_slice_pointer()
                        && matches!(count.node(), K::Variable(v) if v.counted_slice() == Some(*name)) =>
                {
                    Some(*name)
                }
                _ => None,
            }
        }
        AddressBase::FunctionSymbolic(name)
            if p.provenance.is_null()
                && matches!(p.array, Array::Allocation)
                && matches!(
                    p.program_type,
                    ProgramType::Pointer(interned!(ProgramType::Function(_)))
                )
                && value.element_count_root().is_none() =>
        {
            Some(*name)
        }
        _ => None,
    }
}

/// Resolve a name in constant expected time. Frame ids distinguish a shared
/// subterm visited under different declarations, including shadowing.
#[derive(Default)]
pub(in crate::kernel) struct BindingStack {
    positions: ScopedNames<usize>,
    changes: Vec<BindingChange<usize>>,
    pub(in crate::kernel) stack: Vec<Declaration>,
    // Intern each extension of a prefix within this operation. Sibling
    // arms with the same names and types can share a body. An empty arm
    // keeps the outer frame. Distinct shadowing depths remain distinct.
    frames: Vec<Option<usize>>,
    extensions: HashMap<(Option<usize>, Declaration), usize>,
}

impl BindingStack {
    pub(in crate::kernel) fn frame(&self) -> Option<usize> {
        self.frames.last().copied().flatten()
    }

    pub(in crate::kernel) fn enter(&mut self, declarations: Vec<Declaration>) {
        let mut frame = self.frame();
        for decl in declarations {
            let next = self.extensions.len();
            frame = Some(*self.extensions.entry((frame, decl.clone())).or_insert(next));
            self.changes.push(self.positions.change(
                carrier(&decl.1),
                decl.0,
                Some(self.stack.len()),
            ));
            self.stack.push(decl);
        }
        self.frames.push(frame);
    }

    pub(in crate::kernel) fn leave(&mut self, count: usize) {
        self.frames.pop();
        let base = self.stack.len() - count;
        self.positions.restore(&self.changes[base..]);
        self.changes.truncate(base);
        self.stack.truncate(base);
    }

    pub(in crate::kernel) fn position(
        &self,
        name: Variable,
        carrier: BindingCarrier,
    ) -> Option<usize> {
        self.positions.get(carrier, name)
    }
}

#[derive(Clone, Copy)]
pub(in crate::kernel) enum Bindings<'a> {
    Fold(&'a KernelFold),
    Arm(&'a KernelMatchArm),
}

impl Bindings<'_> {
    fn len(self) -> usize {
        match self {
            Self::Fold(_) => 2,
            Self::Arm(arm) => arm.bindings.len(),
        }
    }

    pub(in crate::kernel) fn declarations(self) -> Option<Vec<Declaration>> {
        match self {
            Self::Fold(fold) => Some(fold.body_binders().into()),
            Self::Arm(arm) => arm.bindings.iter().map(declaration).collect(),
        }
    }
}

#[derive(Clone, Copy)]
pub(in crate::kernel) struct Slot<'a> {
    pub index: usize,
    pub value: &'a KernelTerm,
    pub bindings: Option<Bindings<'a>>,
}

impl<'a> Layer<'a> {
    fn slot(self, index: usize) -> Option<Slot<'a>> {
        let value = self.children.get(index)?;
        let bindings = match self.head {
            Head::Fold(fold) if index == 3 => Some(Bindings::Fold(fold)),
            Head::Match(m) if index > 0 => Some(Bindings::Arm(&m.arms[index - 1])),
            _ => None,
        };
        Some(Slot {
            index,
            value,
            bindings,
        })
    }

    pub(in crate::kernel) fn slots(self) -> impl DoubleEndedIterator<Item = Slot<'a>> {
        (0..self.children.len()).map(move |index| self.slot(index).expect("slot index"))
    }
}

impl KernelTerm {
    /// Rebuild just this layer. Immediate types are the formation witnesses
    /// for ordinary operators. Constructors with dependent fields validate
    /// those fields together. In particular a change to a pointer producer
    /// cannot reuse the old result as evidence for its new operands.
    pub(in crate::kernel) fn rebuild(&self, children: Vec<Self>) -> Option<Self> {
        use Head as H;
        let layer = self.node().layer();
        if layer.children == children {
            return Some(self.clone());
        }
        if layer.children.len() != children.len()
            || layer
                .slots()
                .any(|slot| slot.value.ty() != children[slot.index].ty())
        {
            return None;
        }
        let raw = |node| Some(Self::intern(self.ty().clone(), node));
        let one = |mut items: Vec<Self>| items.pop().expect("one typed slot");
        match layer.head {
            H::Atom | H::Variable(_) | H::Input(_) => None,
            H::Call(_) => self.with_call_arguments(children),
            H::Words(name) => raw(K::MachineWordCall {
                name: name.into(),
                arguments: children,
            }),
            H::Fold(fold) => Some(fold.with_arguments(children.try_into().ok()?)?.into_term()),
            H::Match(m) => {
                let mut operands = children.into_iter();
                Some(
                    m.rewritten(
                        operands.next()?,
                        m.arms.iter().cloned().zip(operands).collect(),
                    )?
                    .into_term(),
                )
            }
            H::Constructor(c) => Some(c.with_fields(children)?.into_term()),
            H::Package(operation) => {
                let KernelType::Algebraic(result) = self.ty() else {
                    return None;
                };
                Self::package(result, operation, one(children))
            }
            H::FloatCall(c) => Some(Self::float_call(
                c.format,
                c.name.clone(),
                selected_arguments(layer.children, &c.shared_machine_arguments, children)?,
            )),
            H::AlgebraicCall(c) => Some(Self::algebraic_call(
                c.algebraic_type.clone(),
                c.name.clone(),
                selected_arguments(layer.children, &c.shared_machine_arguments, children)?,
            )),
            H::If => raw(K::If {
                arguments: children.try_into().ok()?,
            }),
            H::Parameter => raw(K::ProgramParameter {
                operand: one(children),
            }),
            H::Array(point) => Self::shared_array_reference(
                point.clone(),
                one(children),
                self.ty().array_reference_element()?,
            ),
            H::ObservedPointer => {
                let source = one(children);
                let pointer = match source.node() {
                    K::ArrayReference { pointer, .. } => pointer,
                    _ => &source,
                };
                pointer.pointer_payload()?;
                Some(Self::observe_pointer_argument(&source))
            }
            H::Integer(operator) => Self::integer_operation(operator, children).ok(),
            H::Observe(format) => raw(K::MachineObservation {
                format,
                operand: one(children),
            }),
            H::IntegerToMachine(destination) => raw(K::IntegerToMachine {
                destination,
                operand: one(children),
            }),
            H::BooleanToMachine(destination) => raw(K::BoolCast {
                destination,
                operand: one(children),
            }),
            H::MachineBinary(format, operator) => raw(K::MachineBinary {
                format,
                operator,
                arguments: children.try_into().ok()?,
            }),
            H::MachineUnary(format, operator) => raw(K::MachineUnary {
                format,
                operator,
                operand: one(children),
            }),
            H::MachineCast(encoding, source, destination) => raw(K::MachineCast {
                encoding,
                source,
                destination,
                operand: one(children),
            }),
            H::FloatNegate => raw(K::FloatNegate {
                operand: one(children),
            }),
            H::FloatBinary(operator) => raw(K::FloatBinary {
                operator,
                arguments: children.try_into().ok()?,
            }),
            H::FloatConvert(source, destination) => raw(K::FloatConvert {
                source,
                destination,
                operand: one(children),
            }),
            H::FloatCompare(format, operator) => raw(K::FloatCompare {
                format,
                operator,
                arguments: children.try_into().ok()?,
            }),
            H::FloatIdentity(format) => raw(K::FloatIdentity {
                format,
                arguments: children.try_into().ok()?,
            }),
            H::FloatClassify(format, classification) => raw(K::FloatClassify {
                format,
                classification,
                operand: one(children),
            }),
            H::BoolEqual => raw(K::BoolEqual {
                arguments: children.try_into().ok()?,
            }),
            H::AlgebraicEqual => raw(K::AlgebraicEqual {
                arguments: children.try_into().ok()?,
            }),
            H::PointerTermEqual => raw(K::PointerTermEqual {
                arguments: children.try_into().ok()?,
            }),
            H::IntegerCompare(operator) => raw(K::IntegerCompare {
                operator,
                arguments: children.try_into().ok()?,
            }),
            H::BoolCompare(format, relation) => raw(K::BoolCompare {
                format,
                relation,
                arguments: children.try_into().ok()?,
            }),
            H::BoolOverflow(format, operation) => raw(K::BoolOverflow {
                format,
                operation,
                arguments: children.try_into().ok()?,
            }),
        }
    }
}

fn selected_arguments(
    before: &[KernelTerm],
    selected: &[Option<SharedMachineIntegerTerm>],
    after: Vec<KernelTerm>,
) -> Option<Vec<(KernelTerm, Option<SharedMachineIntegerTerm>)>> {
    before
        .iter()
        .zip(selected)
        .zip(after)
        .map(|((old, selected), new)| {
            let carrier = match selected {
                Some(word) if old != &new => Some(SharedMachineIntegerTerm::from_shared(
                    word.ty(),
                    new.clone(),
                )?),
                _ => selected.clone(),
            };
            Some((new, carrier))
        })
        .collect()
}

/// Both terms and their shallow keys form DAGs. Dropping the last
/// reference to a child while releasing a parent queues that child for
/// the outermost drop of its type. Rust thus needs one frame per node
/// type, regardless of the depth or sharing of the expression.
pub(in crate::kernel) fn release_node<T: 'static>(
    pending: &'static std::thread::LocalKey<std::cell::RefCell<Option<Vec<T>>>>,
    key: T,
) {
    let outermost = pending.try_with(|released| {
        let mut released = released.borrow_mut();
        match released.as_mut() {
            Some(queue) => {
                queue.push(key);
                None
            }
            None => {
                *released = Some(Vec::new());
                Some(key)
            }
        }
    });
    let Ok(Some(key)) = outermost else {
        return;
    };
    drop(key);
    while let Some(key) = pending.with(|released| released.borrow_mut().as_mut().and_then(Vec::pop))
    {
        drop(key);
    }
    pending.with(|released| *released.borrow_mut() = None);
}

#[cfg(test)]
mod tests;
