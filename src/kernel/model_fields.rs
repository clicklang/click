//! What a fresh model-field variable stands for.
//!
//! A resource instance that survives a call keeps its identity and gets fresh
//! field variables, so a contract that promises nothing about a field leaves
//! the reader holding `v1000002`. There is nothing in the term to recover: the
//! field value is stored *inside* the instance fact, and a projection is
//! resolved at lowering to whatever instance carries that identity then.
//!
//! So the mint records it. The path that mints a fresh field variable records
//! its origin on its state's mint log (`ExecutionState::record_mint`): the
//! instance it belongs to, the field of the schema it is, and **why** it was
//! minted, which the mint site is the only place that knows. A later step that
//! moves the value into another instance (`fold`) records its new holder the
//! same way. A refusal then spells the variable `c.rank` and says which step
//! replaced it, instead of printing a kernel name.
//!
//! The origin travels with the path, as the mint does: every state descended
//! from the mint finds it in one lookup, and a sibling path, which may have
//! drawn the same variables, never sees it. One map insert per fresh field
//! variable at the site that already mints it.
//!
//! Diagnostics and proof expansion use this provenance to recover a source
//! name. No kernel rule or premise depends on it.

use crate::kernel::OffsetTree;
use crate::kernel::primitives::{
    AlgebraicTerm, AlgebraicTermNode, InstanceId, IntegerTerm, Variable,
};
use std::sync::Arc;

/// The variable a freshly minted field value is, for all three field kinds. A
/// value that is not a bare variable was not minted as an arbitrary model and
/// has no origin.
pub(crate) fn algebraic_value_variable<'a>(
    value: impl Into<crate::kernel::ResourceFieldValue<'a>>,
) -> Option<Variable> {
    match value.into() {
        crate::kernel::ResourceFieldValue::Integer(IntegerTerm::Variable(variable)) => {
            Some(*variable)
        }
        crate::kernel::ResourceFieldValue::Algebraic(AlgebraicTerm {
            node: AlgebraicTermNode::Variable(variable),
            ..
        }) => Some(*variable),
        crate::kernel::ResourceFieldValue::Program(crate::kernel::ProgramValue::Pointer(
            pointer,
        )) => match (&pointer.address().base, pointer.address().offset.view()) {
            (
                crate::kernel::AddressBase::Symbolic(variable),
                crate::kernel::OffsetView::Constant(0),
            ) if pointer.address() == pointer.provenance() => Some(*variable),
            _ => None,
        },
        crate::kernel::ResourceFieldValue::Program(value) => {
            crate::kernel::spec::program_value_bitvector_input(value.numeric_value())
                .and_then(crate::kernel::MachineOperandView::variable)
                .copied()
        }
        _ => None,
    }
}

/// One mint: the step that replaced an instance's model. Drawn from a
/// session-wide counter, not from the fresh variables the mint drew, because
/// sibling paths (the arms of a `match`) draw the same variables. The path
/// that made the mint logs it (`ExecutionState::mint_log`), and the surface
/// names it where the transition that made it is recorded.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct MintId(u64);

impl MintId {
    /// A mint no other in this verification session is: one counter step.
    pub(crate) fn next() -> Self {
        NEXT_MINT.with(|next| {
            let id = next.get();
            next.set(id + 1);
            Self(id)
        })
    }

    #[cfg(test)]
    pub(crate) fn for_test(id: u64) -> Self {
        Self(id)
    }
}

/// The bound on each table, in the style of the other per-session memos: a
/// verification that somehow mints more field variables than this loses the
/// spellings rather than growing without limit.
const MAX_REGISTERED: usize = 100_000;

/// Which step replaced an instance's model, recorded at the mint.
///
/// This is not a guess reconstructed from a refusal site: the recorded memory
/// history says nothing about model fields (no `MemoryDerivation` edge carries it),
/// and the only place that knows why a field vector is fresh is the place that
/// made it fresh.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ModelMint {
    /// A call returned ownership of the instance. Its identity survived and its
    /// field values did not, so only the callee's own `ensures` relate the two.
    /// `by_proof_step` records that the call was a tactic or lemma
    /// application, which runs no target-language statement: no program
    /// point names what it minted.
    CallReturn {
        callee: Arc<str>,
        by_proof_step: bool,
    },
    /// A contract's `produces` created the instance at the call;
    /// `by_proof_step` as for [`ModelMint::CallReturn`].
    Produced {
        callee: Arc<str>,
        by_proof_step: bool,
    },
    /// A loop head havocked the model of a binder the loop declares, so the
    /// body starts from an arbitrary model of it.
    LoopHead,
    /// A mutex acquisition handed out the resource the mutex protects, with
    /// an arbitrary model: only the mutex's invariant relates it to the
    /// model it had when it was released.
    MutexAcquisition,
    /// A loop binder took ownership of another instance and now names its model.
    LoopRebind,
    /// Contract/implementation refinement drew one arbitrary model for both
    /// sides of the comparison.
    Refinement,
    /// A join's `ensuring` interface named the instance. Its arms may hold
    /// different models, so the rejoined proof holds an arbitrary one and
    /// knows of it only what the interface's facts state.
    Join,
    /// The contract's own entry model, which `old(..)` names. This one is
    /// minted on the surface side, where the binder is elaborated. Keep its
    /// spelling with the variable because a resource identity can be reused
    /// by a different binder.
    ContractEntry { owner: Arc<str> },
}

impl ModelMint {
    /// The tactic or lemma whose application made this mint, where a proof
    /// step made it. A proof step runs no target-language statement, so no
    /// program point names what it minted.
    pub(crate) fn proof_step_callee(&self) -> Option<&str> {
        match self {
            ModelMint::CallReturn {
                callee,
                by_proof_step: true,
            }
            | ModelMint::Produced {
                callee,
                by_proof_step: true,
            } => Some(callee),
            _ => None,
        }
    }
}

/// One fresh model-field variable: which instance's field it is, and why it
/// exists.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ModelFieldOrigin {
    /// The instance the field belongs to, by the identity the state indexes.
    pub(crate) identity: InstanceId,
    /// The field's declared name, for spelling `c.rank`.
    pub(crate) field: Arc<str>,
    pub(crate) field_index: usize,
    pub(crate) minted_by: ModelMint,
    /// The point the mint starts from, as its instance records it
    /// (`crate::kernel::IntroducedAt::point`).
    pub(crate) minted_at: Option<crate::kernel::program_point::ProgramPointId>,
    /// The mint itself, which the path that made it logs.
    pub(crate) mint_id: Option<MintId>,
    /// The instance that holds the value now, where a step other than the
    /// mint moved it: a `fold` that built a new instance from it. The fields
    /// above stay the minted holder, which the states up to the move hold
    /// it in; this is the holder the current state holds it in.
    pub(crate) holder: Option<ModelFieldHolder>,
}

/// One instance field that holds a model-field value, with the binder that
/// spells the instance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ModelFieldHolder {
    pub(crate) identity: InstanceId,
    pub(crate) field: Arc<str>,
    pub(crate) field_index: usize,
    /// An instance identity can be reused by a different binder, so a moved
    /// value keeps the spelling of the binder that received it.
    pub(crate) owner: Option<Arc<str>>,
}

impl ModelFieldOrigin {
    /// The instance field the mint placed the value in.
    pub(crate) fn minted_holder(&self) -> ModelFieldHolder {
        ModelFieldHolder {
            identity: self.identity,
            field: self.field.clone(),
            field_index: self.field_index,
            owner: match &self.minted_by {
                ModelMint::ContractEntry { owner } => Some(owner.clone()),
                // Any other mint is spelled by the binder that names the
                // instance where the value is read, which only the proof's
                // scope knows.
                _ => None,
            },
        }
    }

    /// The instance field that holds the value in the current state: the
    /// one a recorded move placed it in, else the minted one.
    pub(crate) fn current_holder(&self) -> ModelFieldHolder {
        self.holder.clone().unwrap_or_else(|| self.minted_holder())
    }
}

thread_local! {
    static OPENED_CHILD_IDS: std::cell::RefCell<
        std::collections::HashMap<crate::kernel::primitives::ResourceOccurrenceId, std::collections::HashMap<String, InstanceId>>,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
    static OPENED_CHILD_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static NEXT_MINT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// The default identity of a child exposed from this exact owned occurrence.
/// Replaying an opening selects the same ID; folding a replacement creates a
/// new occurrence. These instance-only IDs are disjoint from source IDs and
/// the kernel execution counter.
pub(super) fn opened_child_identity(
    parent: crate::kernel::primitives::ResourceOccurrenceId,
    slot: &str,
) -> Option<InstanceId> {
    crate::instrumentation::record_deterministic_work(1);
    OPENED_CHILD_IDS.with(|registry| {
        let mut registry = registry.borrow_mut();
        let children = registry.entry(parent).or_default();
        if let Some(identity) = children.get(slot) {
            return Some(*identity);
        }
        OPENED_CHILD_COUNT.with(|count| {
            static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1 << 62);
            if count.get() >= MAX_REGISTERED {
                return None;
            }
            count.set(count.get() + 1);
            let identity = InstanceId::from_variable(Variable(
                NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
            ));
            children.insert(slot.to_owned(), identity);
            Some(identity)
        })
    })
}

/// The minted field variables of one instance, with what each stands for:
/// one entry per field of the schema the mint already walked. The path that
/// made the mint records them (`ExecutionState::record_mint`).
pub(crate) fn minted_field_origins<'a>(
    identity: InstanceId,
    field_names: impl IntoIterator<Item = &'a str>,
    values: impl IntoIterator<Item = Option<Variable>>,
    minted_by: &ModelMint,
    minted_at: Option<crate::kernel::program_point::ProgramPointId>,
    mint_id: Option<MintId>,
) -> Vec<(Variable, ModelFieldOrigin)> {
    field_names
        .into_iter()
        .zip(values)
        .enumerate()
        .filter_map(|(field_index, (field, variable))| {
            Some((
                variable?,
                ModelFieldOrigin {
                    identity,
                    field: Arc::from(field),
                    field_index,
                    minted_by: minted_by.clone(),
                    minted_at,
                    mint_id,
                    holder: None,
                },
            ))
        })
        .collect()
}

/// The origins of the fields of an instance a step just minted, from the
/// introduction the instance records.
pub(crate) fn minted_instance_origins(
    instance: &crate::kernel::ResourceInstance,
) -> Vec<(Variable, ModelFieldOrigin)> {
    let Some(introduced) = instance.introduction() else {
        return Vec::new();
    };
    minted_field_origins(
        instance.identity(),
        instance
            .schema()
            .fields()
            .iter()
            .map(|(name, _)| name.as_str()),
        instance.fields().iter().map(algebraic_value_variable),
        &introduced.minted_by,
        Some(introduced.point),
        introduced.mint_id,
    )
}

impl ModelFieldOrigin {
    /// The reader's own spelling of the variable: `c.rank`, or `old(c.rank)`
    /// when it is the contract's entry model, which is the version `old(..)`
    /// names in source.
    ///
    /// `None` unless both halves are known: a half-spelled name would be worse
    /// than the kernel variable it replaced, because it would look like source
    /// the reader could search for.
    pub(crate) fn surface(&self) -> Option<String> {
        let holder = self.current_holder();
        let field = format!("{}.{}", holder.owner?, holder.field);
        Some(match self.minted_by {
            ModelMint::ContractEntry { .. } => format!("old({field})"),
            _ => field,
        })
    }

    /// `old(owner.field)` for a contract's own entry model: that spelling
    /// always denotes it, since the entry model never changes. `None` for any
    /// other mint, including a model a later step replaced, whose source name
    /// depends on the point it is read at.
    pub(crate) fn entry_surface(&self) -> Option<String> {
        let ModelMint::ContractEntry { owner } = &self.minted_by else {
            return None;
        };
        Some(format!("old({owner}.{})", self.field))
    }
}

/// A population's function-entry count, as a diagnostic spells it: the
/// family, its anchor pointer, and how many wildcard arguments follow it.
#[derive(Clone, Debug)]
pub(crate) struct PopulationEntryCount {
    pub(crate) family: Arc<str>,
    pub(crate) anchor: crate::kernel::Address,
    pub(crate) wildcards: usize,
    /// An exact member's arguments, anchor first, for the entry count of
    /// one member, `old(count(R(a, k)))`; `None` for a population's total.
    pub(crate) member: Option<Arc<[crate::kernel::AlgebraicValue]>>,
    /// Whether a lock acquired the import this count belongs to, so the
    /// count is the one the lock returned rather than the entry value.
    pub(crate) acquired: bool,
}

/// How many mints this session has drawn, which a reusable session captures
/// and restores with its other counters.
pub(crate) fn mint_count() -> u64 {
    NEXT_MINT.with(std::cell::Cell::get)
}

pub(crate) fn reset_mints(count: u64) {
    NEXT_MINT.with(|next| next.set(count));
}

pub(crate) fn clear_model_field_registry() {
    OPENED_CHILD_IDS.with(|registry| registry.borrow_mut().clear());
    OPENED_CHILD_COUNT.with(|count| count.set(0));
}
