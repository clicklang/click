//! Congruence under a binder. A body is a template with typed bound
//! positions and captures of free values. Template classes never contain
//! program values. In particular a fact about a free name cannot be used
//! at a shadowed occurrence of that name. A merge of captured values reaches
//! the template through the ordinary parent-use index.
use super::super::MatchCarrier;
use super::*;
use crate::kernel::proof::term_rewrite::{self, BindingCarrier};
use crate::kernel::{
    KernelAddressOffset as Offset, SharedAddress, SharedAddressOffset, SharedPointer,
};
use crate::kernel::{
    KernelFoldIndex, KernelIntegerOperator, KernelTerm, KernelTermNode as K, KernelType,
};
use std::collections::HashMap;

mod addresses;
use crate::kernel::primitives::structure::{
    BindingStack, Declaration, Head, carrier, plain_pointer_name,
};
use addresses::{AddressRole, Bounds, cell};

type Arm = (String, Vec<KernelType>);

/// The scope, order and sorts of declarations are semantic. The spellings
/// and variable ids of the declarations are retained only by the producer.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::kernel::equality_graph::terms) enum Binder {
    Fold(KernelFoldIndex),
    Match(Arc<[Arm]>),
}

impl Binder {
    fn of(term: &KernelTerm) -> Self {
        match term.node() {
            K::Fold(fold) => Self::Fold(fold.index),
            K::Match(matched) => Self::Match(
                matched
                    .scoped_arms()
                    .map(|(arm, _)| {
                        (
                            arm.variant.clone(),
                            arm.bindings.iter().map(|b| b.ty().clone()).collect(),
                        )
                    })
                    .collect(),
            ),
            _ => unreachable!("binder"),
        }
    }

    // The endpoints and seed are ordinary operands, as is a match's scrutinee.
    fn outside(&self) -> usize {
        match self {
            Self::Fold(_) => 3,
            Self::Match(_) => 1,
        }
    }
}

/// Only the immediate operator is needed. Every argument, including
/// captures, already carries its own type. No keys own expression trees.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::kernel::equality_graph::terms) enum Template {
    Bound(usize),
    Count(usize),
    Capture,
    Binder(Binder),
    Call(Arc<str>, Option<MachineIntegerType>),
    Words(Arc<str>),
    Constructor(Arc<str>),
    Package(crate::kernel::PackageOperation),
    If,
    Parameter,
    Array(Option<crate::kernel::program_point::ReadKey>),
    ObservedPointer,
    Read(ReadKey, ReadResult),
    NumericAddress,
    Pointer(Bounds, bool),
    PointerCase(bool),
    Address(AddressRole),
    CaptureAddress(AddressRole),
    CaptureOffset,
    AddOffset,
    Scale32(i64),
    Scale64(i64, bool),
    OffsetName(Variable),
    Integer(KernelIntegerOperator),
    Observe(MachineIntegerType),
    IntegerToMachine,
    BooleanToMachine,
    MachineBinary(MachineIntegerType, MachineBinaryOp),
    MachineUnary(MachineIntegerType, crate::kernel::MachineUnaryOp),
    MachineCast(MachineCastSpelling, MachineIntegerType, MachineIntegerType),
    FloatNegate,
    FloatBinary(crate::kernel::FloatBinaryOperator),
    FloatConvert(ProgramType, ProgramType),
    Predicate(ConditionKind),
    Classify(KernelFloatType, crate::kernel::FloatClassification),
    // Checked descriptors without expression children retain the exact
    // environment as well. The same address may refer to different binders.
    Payload(u64),
    Scope(Variable),
}

impl Template {
    fn operation(term: &KernelTerm) -> Option<Self> {
        use ConditionKind as C;
        Some(match term.node().layer().head {
            Head::Package(op) => Self::Package(op.clone()),
            Head::Constructor(c) => Self::Constructor(c.variant.as_str().into()),
            Head::AlgebraicCall(c) => Self::Call(Arc::from(&*c.name), None),
            Head::FloatCall(c) => Self::Call(Arc::from(&*c.name), None),
            Head::Call(name) => Self::Call(name.into(), declared_machine(term.declared_result())),
            Head::Words(name) => Self::Words(name.into()),
            Head::If => Self::If,
            Head::Parameter => Self::Parameter,
            Head::Array(point) => {
                Self::Array(point.as_ref().map(ProgramPoint::congruence_read_key))
            }
            Head::ObservedPointer => Self::ObservedPointer,
            Head::Integer(op) => Self::Integer(op),
            Head::Observe(format) => Self::Observe(format),
            Head::IntegerToMachine(_) => Self::IntegerToMachine,
            Head::BooleanToMachine(_) => Self::BooleanToMachine,
            Head::MachineBinary(format, op) => Self::MachineBinary(format, op),
            Head::MachineUnary(format, op) => Self::MachineUnary(format, op),
            Head::MachineCast(encoding, source, destination) => {
                Self::MachineCast(encoding, source, destination)
            }
            Head::FloatNegate => Self::FloatNegate,
            Head::FloatBinary(op) => Self::FloatBinary(op),
            Head::FloatConvert(source, destination) => Self::FloatConvert(source, destination),
            Head::FloatCompare(format, op) => Self::Predicate(C::FloatCompare(format, op)),
            Head::FloatIdentity(format) => Self::Predicate(C::FloatIdentity(format)),
            Head::FloatClassify(format, kind) => Self::Classify(format, kind),
            Head::BoolEqual => Self::Predicate(C::BoolEq),
            Head::AlgebraicEqual => Self::Predicate(C::AlgebraicEq),
            Head::PointerTermEqual => Self::Predicate(C::PointerCasesEq),
            Head::IntegerCompare(op) => Self::Predicate(C::Integer(op)),
            Head::BoolCompare(format, relation) => {
                Self::Predicate(if relation == CompareRelation::Equal {
                    C::MachineEq(W::native(format))
                } else {
                    C::Order(format, relation)
                })
            }
            Head::BoolOverflow(format, op) => Self::Predicate(C::Overflow(format, op)),
            Head::Variable(_) | Head::Atom | Head::Fold(_) | Head::Match(_) => {
                unreachable!("leaf or binder")
            }
            Head::Input(_) => return None,
        })
    }
}

#[derive(Clone, Copy)]
enum Part<'a> {
    // Defer registration of a maximal free subtree. Its normal registrar
    // will consume all of it, regardless of its depth.
    Free(&'a KernelTerm),
    FreePointer(&'a SharedPointer),
    FreeAddress(AddressRole, &'a SharedAddress),
    FreeOffset(&'a SharedAddressOffset),
    Open { node: u64, first: usize },
}

impl Part<'_> {
    fn first(&self) -> usize {
        match *self {
            Self::Open { first, .. } => first,
            _ => usize::MAX,
        }
    }
}

enum Task<'a> {
    Visit(&'a KernelTerm),
    // A finish action remembers the start of its inputs in the value
    // stack. This also covers native operands outside term.children().
    Finish(&'a KernelTerm, Template, usize),
    Remember(&'a KernelTerm),
    Enter(Vec<Declaration>),
    Leave(usize),
    Payload(&'a KernelTerm),
    Offset(&'a SharedAddressOffset),
    FinishOffset(&'a SharedAddressOffset, Template, usize),
    Address(&'a KernelTerm, AddressRole, &'a SharedAddress),
    FinishAddress(
        &'a KernelTerm,
        AddressRole,
        &'a SharedAddress,
        Option<usize>,
    ),
    Pointer(&'a KernelTerm, &'a SharedPointer),
    FinishPointer(&'a SharedPointer, Bounds, usize),
}

#[derive(Default)]
struct Scope {
    bindings: BindingStack,
    // Exact keys for opaque inputs are needed only along paths that use one.
    exact: Vec<u64>,
}

impl Scope {
    fn bound<'a>(&self, graph: &mut TermClasses, ty: &KernelType, first: usize) -> Part<'a> {
        let position = self.bindings.stack.len() - first - 1;
        let node = graph.template(ty, Template::Bound(position), 0);
        Part::Open { node, first }
    }

    fn native<'a>(&mut self, graph: &mut TermClasses, term: &'a KernelTerm) -> Part<'a> {
        if term_rewrite::independent_of_binders(term, |v, sort| {
            self.bindings.position(v, sort).is_some()
        }) {
            Part::Free(term)
        } else {
            Part::Open {
                node: self.payload(graph, term),
                first: 0,
            }
        }
    }

    fn payload(&mut self, graph: &mut TermClasses, term: &KernelTerm) -> u64 {
        let head = graph.template(term.ty(), Template::Payload(term.id()), 1);
        self.in_environment(graph, head)
    }

    fn in_environment(&mut self, graph: &mut TermClasses, head: u64) -> u64 {
        if self.exact.is_empty() {
            self.exact.push(graph.intern_node(Node::EmptyScope));
        }
        for (name, ty) in &self.bindings.stack[self.exact.len() - 1..] {
            let head = graph.template(ty, Template::Scope(*name), 1);
            self.exact
                .push(graph.apply(head, *self.exact.last().unwrap()));
        }
        graph.apply(head, *self.exact.last().unwrap())
    }
}

impl TermClasses {
    fn template(&mut self, ty: &KernelType, op: Template, arity: usize) -> u64 {
        self.intern_node(Node::Template(ty.clone(), Arc::new(op), arity))
    }

    fn free_value(&mut self, term: &KernelTerm) -> u64 {
        if let Some((_, class)) = self.binder_classes.get(&term.id()) {
            return *class;
        }
        match term.ty() {
            KernelType::Algebraic(_) => self.intern_expression(Work::AlgebraicRoot(term)),
            KernelType::Integer => self.intern_expression(integer_work(term)),
            KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some() => self
                .intern_shared_machine(
                    term,
                    W::native(MachineIntegerType::from_program_type(*ty).unwrap()),
                ),
            KernelType::Program(ty) if KernelFloatType::from_program_type(*ty).is_some() => {
                self.intern_float(term)
            }
            KernelType::Bool => self.guard_node(term),
            _ if term.pointer_choice_type().is_some() => {
                self.condition_tree(term).expect("checked pointer choice")
            }
            _ => self.intern_expression(Work::RootArgument(term, RootArgumentMode::Argument)),
        }
    }

    fn body_part(&mut self, part: Part<'_>) -> u64 {
        match part {
            Part::Open { node, .. } => node,
            Part::FreePointer(pointer) => {
                let value = pointer.export().expect("complete pointer operand");
                let class = self.intern_pointer_argument(&value);
                let ty = KernelType::Program(value.program_type());
                let head = self.template(&ty, Template::Capture, 1);
                self.apply(head, class)
            }
            Part::FreeAddress(role, address) => {
                let value = address.export().expect("checked address");
                let class = match role {
                    AddressRole::Numeric => self.numeric_address(&value),
                    AddressRole::Structured => {
                        self.address(value.base.clone(), value.offset.clone()).0
                    }
                    AddressRole::Provenance => self.provenance_node(&value),
                    AddressRole::Owner => self.bounds_owner_node(&value),
                };
                let head = self.template(&KernelType::Integer, Template::CaptureAddress(role), 1);
                self.apply(head, class)
            }
            Part::FreeOffset(offset) => {
                let value = AddressOffset::try_from_shared(offset.clone()).expect("checked offset");
                let class = self.intern(&value);
                let head = self.template(&KernelType::Integer, Template::CaptureOffset, 1);
                self.apply(head, class)
            }
            Part::Free(term) => {
                let class = self.free_value(term);
                let head = self.template(term.ty(), Template::Capture, 1);
                self.apply(head, class)
            }
        }
    }

    fn open_application<'a>(
        &mut self,
        ty: &KernelType,
        op: Template,
        args: &[Part<'_>],
        first: usize,
    ) -> Part<'a> {
        let mut node = self.template(ty, op, args.len());
        for &arg in args {
            let child = self.body_part(arg);
            node = self.apply(node, child);
        }
        Part::Open { node, first }
    }

    /// Abstract only the body. Endpoints, seeds and scrutinees live in
    /// the surrounding context. An inner binder can itself be a capture
    /// once it mentions no declaration from that context.
    fn finish_binder(&mut self, term: &KernelTerm, binder: Binder, parts: &[Part<'_>]) -> u64 {
        if let Some((_, class)) = self.binder_classes.get(&term.id()) {
            return *class;
        }
        let (result, carrier) = match term.ty() {
            KernelType::Integer => (ResultSort::Integer, MatchCarrier::Integer),
            KernelType::Algebraic(ty) => {
                (ResultSort::Algebraic(ty.clone()), MatchCarrier::Algebraic)
            }
            KernelType::Program(ty) if ty.is_pointer() => {
                (ResultSort::Pointer(*ty), MatchCarrier::Pointer)
            }
            KernelType::Program(ty)
                if let Some(format) = KernelFloatType::from_program_type(*ty) =>
            {
                (ResultSort::Float(format), MatchCarrier::Float)
            }
            KernelType::Program(ty) => {
                let width = scalar_width(*ty).expect("scalar match or fold");
                (ResultSort::Machine(width), MatchCarrier::Machine(width))
            }
            _ => unreachable!("binder result"),
        };
        let outside = binder.outside();
        let head = self.intern_node(Node::Binder(result, binder, parts.len()));
        let Part::Free(first) = parts[0] else {
            unreachable!("closed binder")
        };
        let first = self.free_value(first);
        let mut node = self.apply(head, first);
        for (index, &part) in parts.iter().enumerate().skip(1) {
            let value = if index < outside {
                let Part::Free(term) = part else {
                    unreachable!("closed binder")
                };
                self.free_value(term)
            } else {
                self.body_part(part)
            };
            node = self.apply(node, value);
        }
        self.binder_classes.insert(term.id(), (term.clone(), node));
        if matches!(term.node(), K::Match(_)) {
            self.index_constructor_match(node, term, carrier, first);
        }
        node
    }

    pub(in crate::kernel::equality_graph::terms) fn intern_binder(
        &mut self,
        root: &KernelTerm,
    ) -> u64 {
        if let Some((_, class)) = self.binder_classes.get(&root.id()) {
            return *class;
        }
        let mut scope = Scope::default();
        let mut seen = HashMap::new();
        let mut offsets = HashMap::new();
        let mut pending = vec![Task::Visit(root)];
        let mut parts = Vec::new();
        while let Some(task) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let frame = scope.bindings.frame();
            let key = |term: &KernelTerm| (term.id(), frame);
            let (term, part) = match task {
                Task::Enter(vars) => {
                    scope.bindings.enter(vars);
                    continue;
                }
                Task::Leave(count) => {
                    scope.bindings.leave(count);
                    scope.exact.truncate(scope.bindings.stack.len() + 1);
                    continue;
                }
                Task::Offset(offset) => {
                    if let Some(&part) = offsets.get(&(offset, frame)) {
                        parts.push(part);
                        continue;
                    }
                    let part = match offset.node() {
                        Offset::Add([a, b]) => {
                            pending.push(Task::FinishOffset(
                                offset,
                                Template::AddOffset,
                                parts.len(),
                            ));
                            pending.extend([Task::Offset(b), Task::Offset(a)]);
                            continue;
                        }
                        Offset::Int32Scaled { value, byte_width } => {
                            pending.push(Task::FinishOffset(
                                offset,
                                Template::Scale32(*byte_width),
                                parts.len(),
                            ));
                            pending.push(Task::Visit(value));
                            continue;
                        }
                        Offset::Int64Scaled {
                            value,
                            byte_width,
                            unsigned,
                        } => {
                            pending.push(Task::FinishOffset(
                                offset,
                                Template::Scale64(*byte_width, *unsigned),
                                parts.len(),
                            ));
                            pending.push(Task::Visit(value));
                            continue;
                        }
                        Offset::Variable(v)
                            if scope
                                .bindings
                                .position(*v, BindingCarrier::Program)
                                .is_some() =>
                        {
                            // A raw offset variable has no declared scalar format.
                            let head =
                                self.template(&KernelType::Integer, Template::OffsetName(*v), 1);
                            Part::Open {
                                node: scope.in_environment(self, head),
                                first: 0,
                            }
                        }
                        Offset::Constant(_) | Offset::Variable(_) => Part::FreeOffset(offset),
                    };
                    offsets.insert((offset, frame), part);
                    parts.push(part);
                    continue;
                }
                Task::FinishOffset(offset, op, base) => {
                    let args = &parts[base..];
                    let first = args.iter().map(Part::first).min().unwrap();
                    let part = if first == usize::MAX {
                        Part::FreeOffset(offset)
                    } else {
                        self.open_application(&KernelType::Integer, op, args, first)
                    };
                    parts.truncate(base);
                    offsets.insert((offset, frame), part);
                    parts.push(part);
                    continue;
                }
                Task::Address(term, role, address) => {
                    let local = scope.bound_base(address.atom());
                    if let AddressBase::Match(source) = address.atom() {
                        pending.push(Task::FinishAddress(term, role, address, None));
                        pending.push(Task::Offset(address.offset()));
                        pending.push(Task::Visit(source.term()));
                    } else if local.is_none()
                        && !term_rewrite::independent_address_base(address.atom(), |v, sort| {
                            scope.bindings.position(v, sort).is_some()
                        })
                    {
                        pending.push(Task::Payload(term));
                    } else {
                        pending.push(Task::FinishAddress(term, role, address, local));
                        pending.push(Task::Offset(address.offset()));
                    }
                    continue;
                }
                Task::FinishAddress(term, role, address, local) => {
                    let offset = parts.pop().expect("address offset");
                    let base = if matches!(address.atom(), AddressBase::Match(_)) {
                        parts.pop()
                    } else {
                        local.map(|index| scope.bound(self, &scope.bindings.stack[index].1, index))
                    };
                    parts.push(scope.address_part(self, term, role, address, base, offset));
                    continue;
                }
                Task::Pointer(term, pointer) => {
                    scope.visit_pointer(self, term, pointer, &mut pending, &mut parts);
                    continue;
                }
                Task::FinishPointer(pointer, bounds, base) => {
                    let args = &parts[base..];
                    let first = args.iter().map(Part::first).min().unwrap();
                    let part = if first == usize::MAX {
                        Part::FreePointer(pointer)
                    } else {
                        let ty = KernelType::Program(pointer.node().program_type);
                        let op = Template::Pointer(bounds, pointer.element_count_root().is_some());
                        self.open_application(&ty, op, args, first)
                    };
                    parts.truncate(base);
                    parts.push(part);
                    continue;
                }
                Task::Payload(term) => {
                    parts.push(Part::Open {
                        node: scope.payload(self, term),
                        first: 0,
                    });
                    continue;
                }
                Task::Visit(term) => {
                    if let Some(&part) = seen.get(&key(term)) {
                        parts.push(part);
                        continue;
                    }
                    let part = match term.node() {
                        K::Fold(_) | K::Match(_) => {
                            pending.push(Task::Finish(
                                term,
                                Template::Binder(Binder::of(term)),
                                parts.len(),
                            ));
                            for slot in term.node().layer().slots().rev() {
                                let Some(scope) = slot.bindings else {
                                    pending.push(Task::Visit(slot.value));
                                    continue;
                                };
                                let Some(vars) = scope.declarations() else {
                                    // No free capture through a foreign declaration.
                                    pending.push(Task::Payload(term));
                                    continue;
                                };
                                pending.push(Task::Leave(vars.len()));
                                pending.push(Task::Visit(slot.value));
                                pending.push(Task::Enter(vars));
                            }
                            continue;
                        }
                        _ if scope.bindings.stack.is_empty() => Part::Free(term),
                        K::Variable(name) => {
                            if let Some(first) = scope.bindings.position(*name, carrier(term.ty()))
                            {
                                scope.bound(self, term.ty(), first)
                            } else if let Some(first) = name
                                .counted_slice()
                                .and_then(|v| scope.bindings.position(v, BindingCarrier::Program))
                                && matches!(&scope.bindings.stack[first].1, KernelType::Program(ty) if ty.is_slice_pointer())
                            {
                                let position = scope.bindings.stack.len() - first - 1;
                                let node = self.template(term.ty(), Template::Count(position), 0);
                                Part::Open { node, first }
                            } else if name.counted_slice().is_some()
                                || crate::kernel::is_load_variable(name)
                            {
                                scope.native(self, term)
                            } else {
                                Part::Free(term)
                            }
                        }
                        K::Pointer(pointer)
                        | K::PointerArithmetic { value: pointer, .. }
                        | K::PointerCall { value: pointer, .. } => {
                            pending.push(Task::Remember(term));
                            pending.push(Task::Pointer(term, pointer));
                            continue;
                        }
                        K::PointerEqual(pair) => {
                            pending.push(Task::Finish(
                                term,
                                Template::Predicate(ConditionKind::PointerEq),
                                parts.len(),
                            ));
                            pending.extend(
                                pair.arguments()
                                    .iter()
                                    .rev()
                                    .map(|p| Task::Pointer(term, p)),
                            );
                            continue;
                        }
                        K::AddressEqual { arguments, .. } => {
                            pending.push(Task::Finish(
                                term,
                                Template::Predicate(ConditionKind::AddressEq),
                                parts.len(),
                            ));
                            pending.extend(
                                arguments
                                    .iter()
                                    .rev()
                                    .map(|a| Task::Address(term, AddressRole::Structured, a)),
                            );
                            continue;
                        }
                        K::AddressOffsetEqual { arguments } => {
                            pending.push(Task::Finish(
                                term,
                                Template::Predicate(ConditionKind::OffsetEq),
                                parts.len(),
                            ));
                            pending.extend(arguments.iter().rev().map(Task::Offset));
                            continue;
                        }
                        K::ThreadHandle(_)
                        | K::IntegerLiteral(_)
                        | K::MachineLiteral(_)
                        | K::BoolLiteral(_)
                        | K::FloatLiteral { .. } => Part::Free(term),
                        _ => {
                            if let Some((op, address)) = cell(term) {
                                pending.push(Task::Finish(term, op, parts.len()));
                                pending.push(Task::Address(term, AddressRole::Numeric, address));
                                continue;
                            } else if let Some(op) = Template::operation(term) {
                                pending.push(Task::Finish(term, op, parts.len()));
                                pending.extend(term.children().iter().rev().map(Task::Visit));
                                continue;
                            } else {
                                scope.native(self, term)
                            }
                        }
                    };
                    (term, part)
                }
                Task::Remember(term) => {
                    let part = match parts.pop().expect("pointer operand") {
                        Part::FreePointer(_) => Part::Free(term),
                        part => part,
                    };
                    (term, part)
                }
                Task::Finish(term, op, base) => {
                    let args = &mut parts[base..];
                    let first = args.iter().map(Part::first).min().unwrap_or(usize::MAX);
                    let part = if first >= scope.bindings.stack.len() {
                        if let Template::Binder(binder) = op {
                            self.finish_binder(term, binder, args);
                        }
                        Part::Free(term)
                    } else {
                        self.mark_pointer_cases(term, &op, args);
                        self.open_application(term.ty(), op, args, first)
                    };
                    parts.truncate(base);
                    (term, part)
                }
            };
            seen.insert(key(term), part);
            parts.push(part);
        }
        self.binder_classes
            .get(&root.id())
            .expect("closed binder")
            .1
    }
}

pub(in crate::kernel::equality_graph::terms) fn scalar_width(ty: ProgramType) -> Option<W> {
    if ty == ProgramType::Bool {
        Some(W::Bits8)
    } else {
        MachineIntegerType::from_program_type(ty).map(W::native)
    }
}
