//! The equality rule belongs to the edge, even when a producer schedules
//! several kinds of consequence during one pass through the worklist.
//! The rule replaces the old affine flag. Only tests keep a parallel sort
//! index. Closure never reconstructs a proof from the source terms.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum MergeRule {
    // Equations defining indexed views of an address, offset or pointer.
    AddressDefinition,
    CoordinateDefinition,
    OffsetDefinition,
    PointerCallDefinition,
    PointerMatchDefinition,
    // Checked premises and their consequences.
    AddressEquality,
    OffsetEquality,
    AlgebraicEquality,
    MachineEquality,
    IntegerEquality,
    BoolEquality,
    FloatIdentity,
    PointerEquality,
    ReadDomain,
    ReadTransport,
    BaseCancellation,
    SameBasePredicate,
    ScaleConstant,
    DefinedProduct,
    ConstructorField,
    MatchArm,
    Congruence,
    // Numerical identities. Each fires only at its own producer.
    IntegerIdentity,
    WordIdentity,
    Residue,
    ObservationRoundTrip,
    BoolCast,
    ByteInverse,
    NarrowRepresentation,
    Distribution,
    Composition,
    Reinterpretation,
    Promotion,
}

impl MergeRule {
    pub(super) fn is_definition(self) -> bool {
        matches!(
            self,
            Self::AddressDefinition
                | Self::CoordinateDefinition
                | Self::OffsetDefinition
                | Self::PointerCallDefinition
                | Self::PointerMatchDefinition
        )
    }
}

#[derive(Clone, Default)]
pub(super) struct PendingUnions(Vec<(u64, u64, MergeRule)>);

impl PendingUnions {
    pub(super) fn push(&mut self, rule: MergeRule, (left, right): (u64, u64)) {
        self.0.push((left, right, rule));
    }

    pub(super) fn pop(&mut self) -> Option<(u64, u64, MergeRule)> {
        self.0.pop()
    }

    pub(super) fn append(&mut self, other: &mut Self) {
        self.0.append(&mut other.0);
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

#[cfg(test)]
pub(super) use audit::Sorts;

#[cfg(test)]
mod audit {
    use super::super::{Application, Int32Unary, IntegerOperation, Node, congruence::ArgumentTag};
    use super::MergeRule;
    use crate::kernel::{AlgebraicType, CarrierWidth as W, ProgramType};

    #[derive(Clone, Debug, PartialEq, Eq)]
    enum Domain {
        Bits(W),
        Float(crate::kernel::KernelFloatType),
        Bool,
        Integer,
        Algebraic(AlgebraicType),
        Address,
        Offset,
        Pointer(bool),
        PointerCases(ProgramType),
        PointerCall,
        Bounds,
        Provenance,
        Program(ProgramType),
        Tagged(ArgumentTag),
        Unobserved,
        Template,
        Footprint,
    }

    /// Curried applications retain their result sort and outstanding arity.
    /// A partial application can only merge by congruence on its head.
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct Sort(Domain, usize);

    #[derive(Clone, Default)]
    pub(in super::super) struct Sorts(imbl::Vector<Sort>);

    impl Sorts {
        pub(in super::super) fn record(&mut self, id: u64, node: &Node) {
            use Domain::*;
            use Node as N;
            let sort = match node {
                N::App(app) => match app {
                    Application::Apply(function, _) => {
                        let Sort(result, arity) = &self.0[*function as usize];
                        Sort(result.clone(), arity.checked_sub(1).expect("applied value"))
                    }
                    Application::Condition(..) => Sort(Bool, 0),
                    Application::Int32Unary(Int32Unary::Cast(_, to), _) => {
                        Sort(Bits(W::native(*to)), 0)
                    }
                    Application::Int32Add(..)
                    | Application::Int32Binary(..)
                    | Application::Int32Unary(Int32Unary::Not, _) => Sort(Bits(W::Bits32), 0),
                    Application::UInt64Binary(..) | Application::UInt64Address(_) => {
                        Sort(Bits(W::Bits64), 0)
                    }
                    Application::Address(..)
                    | Application::AddressOffset(..)
                    | Application::AddressShift(..) => Sort(Address, 0),
                    Application::Int32Scaled(..)
                    | Application::Int64Scaled(..)
                    | Application::Add(..) => Sort(Offset, 0),
                    Application::Footprint(..) => Sort(Footprint, 0),
                },
                N::BoolConstant(_) | N::BoolVariable(_) => Sort(Bool, 0),
                N::Guard(_) => Sort(Bool, 0),
                N::BoolCast(ty) | N::IntegerToMachine(ty) => Sort(Bits(W::native(*ty)), 1),
                N::Float(head) => {
                    use super::super::congruence::FloatHead as F;
                    match head {
                        F::Bits(format, _) | F::Variable(format, _) | F::Input(format, _) => {
                            Sort(Float(*format), 0)
                        }
                        F::Binary(format, _) => Sort(Float(*format), 2),
                        F::Negate(format) => Sort(Float(*format), 1),
                        F::Classify(_, _) => Sort(Bool, 1),
                        F::Convert(_, to) => Sort(
                            if let Some(format) =
                                crate::kernel::KernelFloatType::from_program_type(*to)
                            {
                                Float(format)
                            } else {
                                Bits(W::native(
                                    crate::kernel::MachineIntegerType::from_program_type(*to)
                                        .expect("numeric target"),
                                ))
                            },
                            1,
                        ),
                    }
                }
                N::IntegerAtom(_) => Sort(Integer, 0),
                N::IntegerOperation(op) => Sort(
                    Integer,
                    match op {
                        IntegerOperation::Observe(_) | IntegerOperation::Negate => 1,
                        _ => 2,
                    },
                ),
                N::Template(_, _, arity) => Sort(Template, *arity),
                N::EmptyScope => Sort(Template, 0),
                N::MachineBinary(_, w) => Sort(Bits(*w), 2),
                N::MachineUnary(crate::kernel::BitvectorUnaryOp::Cast { to, .. }, _) => {
                    Sort(Bits(W::native(*to)), 1)
                }
                N::MachineUnary(_, w) => Sort(Bits(*w), 1),
                N::Choice(result) | N::Function(result, _, _) | N::Binder(result, _, _) => {
                    use super::super::congruence::ResultSort as R;
                    Sort(
                        match result {
                            R::Machine(w) | R::MachineCall(_, w) | R::Word(w) => Bits(*w),
                            R::UnobservedWord | R::UnobservedMixed(_) => Unobserved,
                            R::Bool => Bool,
                            R::Float(format) => Float(*format),
                            R::Integer => Integer,
                            R::Algebraic(ty) => Algebraic(ty.clone()),
                            R::PointerIdentity => PointerCall,
                            R::Pointer(ty) => Pointer(ty.is_slice_pointer()),
                            R::PointerCases(ty) => PointerCases(*ty),
                        },
                        if let N::Function(_, _, n) | N::Binder(_, _, n) = node {
                            *n
                        } else {
                            3
                        },
                    )
                }
                N::Bits(width, _) => Sort(Bits(*width), 0),
                N::TypeParameter(_) => {
                    Sort(Algebraic(crate::kernel::AlgebraicType::type_value()), 0)
                }
                N::TypeConstructor(_, n) => {
                    Sort(Algebraic(crate::kernel::AlgebraicType::type_value()), *n)
                }
                N::Package(ty, _) => Sort(Algebraic(ty.clone()), 1),
                N::AlgebraicVariable(ty, _) => Sort(Algebraic(ty.clone()), 0),
                N::AlgebraicConstructor(ty, _, n) => Sort(Algebraic(ty.clone()), *n),
                N::Read(_, result) => {
                    use super::super::ReadResult as R;
                    Sort(
                        match result {
                            R::Algebraic(ty) => Algebraic(ty.clone()),
                            R::Float(format) => Float(*format),
                            R::Scalar(kind) => Bits(W::of_load(*kind)),
                            R::PointerAddress(_) => Address,
                            R::Provenance => Provenance,
                            R::Bounds => Bounds,
                        },
                        1,
                    )
                }
                N::PointerFunctionIdentity(_) => Sort(PointerCall, 0),
                N::PointerConstructor { wide } => Sort(Pointer(*wide), 3 + usize::from(*wide)),
                N::BoundsOrigin(_) => Sort(Bounds, 0),
                N::ProvenanceOrigin(_) => Sort(Provenance, 0),
                N::Variable(_) | N::Constant(_) => Sort(Offset, 0),
                N::Void => Sort(Program(ProgramType::Void), 0),
                N::ArgumentTag(tag) => match tag {
                    ArgumentTag::PointerCase(ty, _) => Sort(PointerCases(*ty), 1),
                    ArgumentTag::PointerChoice(ty) => Sort(Tagged(ArgumentTag::Value(*ty)), 1),
                    ArgumentTag::PointerCallProvenance => Sort(Provenance, 1),
                    ArgumentTag::PointerCallAddress => Sort(Address, 1),
                    ArgumentTag::PointerCallBounds => Sort(Bounds, 1),
                    ArgumentTag::PointerRootBounds => Sort(Bounds, 0),
                    ArgumentTag::PointerSubobjectBounds => Sort(Bounds, 2),
                    ArgumentTag::PointerCallCount => Sort(Bits(W::Bits64), 1),
                    _ => Sort(Tagged(*tag), 1),
                },
            };
            assert_eq!(self.0.len(), id as usize);
            self.0.push_back(sort);
        }

        pub(in super::super) fn check(&self, rule: MergeRule, left: u64, right: u64) {
            let a = &self.0[left as usize];
            let b = &self.0[right as usize];
            assert_eq!(a, b, "{rule:?} joined nodes {left} and {right}");
            use Domain::*;
            use MergeRule as R;
            let admits = match rule {
                R::Congruence => return,
                R::AddressDefinition | R::AddressEquality => matches!(a.0, Address),
                R::CoordinateDefinition => matches!(a.0, Bits(W::Bits64)),
                R::OffsetDefinition
                | R::OffsetEquality
                | R::BaseCancellation
                | R::DefinedProduct
                | R::ScaleConstant => matches!(a.0, Offset),
                R::PointerCallDefinition => matches!(a.0, PointerCall | Bounds | Provenance),
                R::PointerEquality | R::PointerMatchDefinition => matches!(a.0, Pointer(_)),
                R::ReadDomain => matches!(a.0, Bounds | Provenance),
                R::AlgebraicEquality => matches!(a.0, Algebraic(_)),
                R::FloatIdentity => matches!(a.0, Float(_)),
                R::IntegerEquality | R::IntegerIdentity => matches!(a.0, Integer),
                R::SameBasePredicate | R::BoolEquality => matches!(a.0, Bool),
                R::BoolCast => matches!(a.0, Bool | Bits(_)),
                R::NarrowRepresentation | R::Residue => matches!(a.0, Bits(W::Bits32)),
                R::ReadTransport => matches!(a.0, Bits(_) | Algebraic(_)),
                R::MachineEquality
                | R::WordIdentity
                | R::ObservationRoundTrip
                | R::ByteInverse
                | R::Distribution
                | R::Composition
                | R::Reinterpretation
                | R::Promotion => matches!(a.0, Bits(_)),
                R::MatchArm => matches!(
                    a.0,
                    Bits(_) | Float(_) | Algebraic(_) | Integer | Pointer(_)
                ),
                R::ConstructorField => true,
            };
            assert!(
                admits && a.1 == 0,
                "{rule:?} on {a:?} at nodes {left} and {right}"
            );
        }
    }

    #[test]
    #[should_panic(expected = "MachineEquality joined nodes 0 and 1")]
    fn detects_a_cross_sort_union_even_if_the_word_is_zero() {
        let mut sorts = Sorts::default();
        sorts.record(0, &Node::Constant(0));
        sorts.record(
            1,
            &Node::literal(crate::kernel::MachineIntegerType::Int32, 0),
        );
        sorts.check(MergeRule::MachineEquality, 0, 1);
    }
}
