//! Planning-only selection of the stated byte equality that says which bytes
//! a value was copied from.
//!
//! `close()` proves that a copied value is defined with the byte laws of
//! `library/bytes.click`. It reads here which of the known facts
//! `representation(d, 0, n) == representation(s, 0, n)` covers the value, and
//! how far into the range the value starts. The fact's origin does not
//! matter: a call's `ensures`, a loop invariant and a `have` are selected
//! alike. Checking never calls this.
use super::SearchPermission;
use crate::kernel::proof::preservation::byte_snapshot;
use crate::kernel::{
    Address, ExecutionValue, LoadKind, MachineOperandView, ProgramPoint, ProgramType, Proposition,
    PureFactContext, Term,
};

/// A scalar the facts say was copied, by its place in the copied bytes.
pub struct CopiedValue {
    /// The selected fact, an equality of two byte snapshots from index zero.
    pub equality: Proposition,
    /// Whether the copy is the equality's left side.
    pub copy_is_left: bool,
    /// How many bytes into each range the value starts.
    pub offset: u64,
    /// Address of the scalar within the source byte range.
    source_address: Address,
    pub value_type: ProgramType,
}

/// One typed read a goal is about: where, at which address and as what type.
pub struct GoalRead {
    pub point: ProgramPoint,
    pub address: Address,
    pub value_type: ProgramType,
}

impl CopiedValue {
    /// Propose the same obligation at the source of this copy. A comparison
    /// retains its other operand verbatim. The caller still has to prove the
    /// proposed statement before applying the byte representation laws.
    /// Use the point selected for the scalar read. A byte snapshot can
    /// name an earlier version of just this allocation.
    pub fn source_goal(
        &self,
        goal: &Proposition,
        side: Option<usize>,
        point: &ProgramPoint,
    ) -> Option<Proposition> {
        let Some(side) = side else {
            let Proposition::MemoryReadDefined { .. } = goal else {
                return None;
            };
            return Some(Proposition::MemoryReadDefined {
                at: point.id(),
                memory: point.seen_memory().memory().clone(),
                point: point.path_link().clone(),
                pointer: self.source_address.clone(),
                value_type: self.value_type,
            });
        };
        let (format, relation, [a, b], true) = goal.machine_comparison_operands()? else {
            return None;
        };
        let kind = LoadKind::of_type(self.value_type)?;
        if LoadKind::of_type(format.program_type()) != Some(kind) {
            return None;
        }
        let source =
            crate::kernel::canonical_read_at(point, &self.source_address, kind).producer(format);
        let read = MachineOperandView::Shared(&source);
        let words = match side {
            0 => [read, b],
            1 => [a, read],
            _ => return None,
        };
        Some(Proposition::condition_is(
            crate::kernel::StoredConditionTerm::machine_compare(format, relation, words),
            true,
        ))
    }
}

impl GoalRead {
    /// The read whose definedness the goal states.
    pub fn of_definedness(goal: &Proposition) -> Option<Self> {
        let Proposition::MemoryReadDefined {
            memory,
            point,
            pointer,
            value_type,
            ..
        } = goal
        else {
            return None;
        };
        Some(Self {
            point: ProgramPoint::of_fact(memory, point),
            address: pointer.clone(),
            value_type: *value_type,
        })
    }

    /// Whether the bytes `base` addresses at `snapshot` hold what this read
    /// reads. A definedness goal names the state it asks about, and that
    /// state's version of the bytes is the snapshot's. A value read names its
    /// own cell's version, and a read made at the snapshot names the same one.
    fn reads_bytes_of(&self, snapshot: &ProgramPoint, base: &Address) -> bool {
        if self.point.read_version_id().is_none() {
            return crate::kernel::array_ref_read_point(&self.point, &base.base) == *snapshot;
        }
        LoadKind::of_type(self.value_type)
            .and_then(|kind| snapshot.point_for_read(&self.address, kind))
            .is_some_and(|point| point == self.point)
    }
}

/// The stated byte equality one side of which holds the value `read` reads:
/// its bytes are those of the version read, and the value lies at a constant
/// distance from its start. The other side must be no later than that
/// version, so an equality is followed from the copy back to its source and
/// not the other way. Facts in `used` are left out.
///
/// It visits each proposition fact once and compares points only for a
/// snapshot equality.
pub fn copied_value(
    context: &PureFactContext,
    read: &GoalRead,
    used: &[Proposition],
) -> Option<CopiedValue> {
    let constant = |term| MachineOperandView::Shared(term).uint64_constant();
    context
        .proposition_facts(SearchPermission::new())
        .find_map(|fact| {
            let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = fact else {
                return None;
            };
            let sides = [byte_snapshot(left)?, byte_snapshot(right)?];
            if used.contains(fact) {
                return None;
            }
            [true, false].into_iter().find_map(|copy_is_left| {
                let [copy, source] = if copy_is_left {
                    [&sides[0], &sides[1]]
                } else {
                    [&sides[1], &sides[0]]
                };
                let base = ExecutionValue::Shared(copy.pointer.clone());
                let base = base.pointer()?.address();
                if constant(copy.start)? != 0
                    || constant(source.start)? != 0
                    || source.point.path_depth() > copy.point.path_depth()
                {
                    return None;
                }
                // The address comes first: most equalities are about others.
                let offset = context.constant_address_gap(&read.address, base)?;
                let offset = u64::try_from(offset).ok()?;
                if !read.reads_bytes_of(copy.point, base) {
                    return None;
                }
                if let Some(bytes) = constant(copy.end)
                    && offset.checked_add(u64::from(read.value_type.byte_width()))? > bytes
                {
                    return None;
                }
                let original = ExecutionValue::Shared(source.pointer.clone());
                let base = original.pointer()?.address();
                let address = if offset == 0 {
                    base.clone()
                } else {
                    let index = crate::kernel::KernelTerm::machine_word(
                        crate::kernel::MachineIntegerType::UInt64,
                        u128::from(offset),
                    );
                    base.offset_by_typed_elements(MachineOperandView::Shared(&index), 1, true, true)
                };
                Some(CopiedValue {
                    equality: fact.clone(),
                    copy_is_left,
                    offset,
                    source_address: address,
                    value_type: read.value_type,
                })
            })
        })
}
