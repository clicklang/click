//! Persistent checked proof-object infrastructure.
//!
//! This module is the kernel-owned home for proof state, branch topology,
//! checked transitions, and finalization authority. The migration begins with
//! branch topology; the remaining checked representation moves here in
//! independently green slices.

pub mod arithmetic_special;
mod branches;
pub mod equality_rewrite;
mod execution;
pub mod preservation;
// `kernel::reasoning` and `kernel::api` reach the state-aware alpha
// identity here for the range-fold congruences, the same way they reach
// `term_rewrite`.
pub(in crate::kernel) mod fact_keys;
pub mod fact_reasoning;
mod facts;
mod integer_affine_atoms;
pub mod integer_arithmetic;

mod integer_bound_exclusion;
pub(crate) mod integer_cast_identity;
mod integer_division_bounds;
mod integer_interval_bounds;
mod integer_multiply_order;
pub(crate) mod integer_operation_identity;
mod integer_product_bounds;
mod integer_quotient_bound;
mod integer_quotient_shift;
mod integer_relation_transport;
pub(in crate::kernel) mod machine_source_match;
mod object;
mod obligations;
pub mod signed_arithmetic;
mod storage;
#[cfg(test)]
mod term_operations_tests;
pub mod term_rewrite;
mod termination;

pub(crate) use branches::ProofBranches;
pub use branches::{BranchId, ProofBranch, ProofBranchState, SplitId};
pub(crate) use execution::CheckedReturnSeed;
pub use execution::OutcomeForkArm;
pub use execution::{
    CaseBinderAllocator, CheckedBranchSplit, CheckedBranchSplitError, CheckedCallEvents,
    CheckedCallOutcomeSplit, CheckedExecutionEvent, CheckedProofCasePartition,
    CheckedResourceObservation, CompletedExecutionFacts, EvidenceRefusal, ExceptionalContinuation,
    ExceptionalEntry, ExecutionFrontier, ExecutionProofCore, ExecutionRegionKind, ExitOwner,
    FrontierPosition, InstanceUnfoldError, LoopControlExit, LoopPhaseSource, OpenedContractEntry,
    OpenedEntryFactSource, OutcomeEvidenceFork, PreparedResourceObservation,
    PreparedResourceOpening, ProofExecutionContinuation, ProofExecutionState,
    RejectedResourceRewriteFact, ResourceRewriteCheckError, ReturnCompositeRewrite,
    UnestablishedInterfaceGoal, checked_branch_fact_is_available, exceptional_region,
    old_reference_state, switch_dispatch_statement, take_unestablished_interface_goal,
};
pub(crate) use execution::{CheckedCallEvent, ContractEntryAuthority, ExecutionEvidence};
#[allow(unused_imports)]
pub use fact_keys::propositions_are_alpha_equal;
/// An opaque comparison key for Surface's fact index. Its representation,
/// including the shared address keys, stays within the kernel.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct MemoryErasedPropositionKey(fact_keys::MemoryErasedPropositionKey);

pub fn memory_erased_proposition_key(
    proposition: &super::Proposition,
) -> MemoryErasedPropositionKey {
    MemoryErasedPropositionKey(fact_keys::memory_erased_proposition_key(proposition))
}

pub use fact_keys::{
    PropositionIdentityKey, proposition_identity_key, proposition_with_canonical_binders,
    quantified_equivalence_index_key,
};
pub(crate) use fact_keys::{QuantifiedEquivalenceKey, proposition_identity_key_declines_shape};
#[cfg(test)]
pub(crate) use fact_keys::{alpha_proposition_key_visits, reset_alpha_proposition_key_visits};
pub(in crate::kernel) use facts::clear_selected_atom_cache;
#[cfg(any(test, feature = "test-support"))]
pub use facts::reserved_fact_variable_entries;
pub(crate) use facts::restore_range_span_spelling;
#[cfg(any(test, feature = "test-support"))]
pub use facts::take_fact_entry_counts;
pub use facts::{PropositionSource, PureFactStore, is_definedness_guard};
pub use object::{
    CheckedOpening, ExecutionUpdateError, FrontierSplitError, PreparedLoopInvariantEdge,
    ProofFocusError, ProofJoinError, ProofObject, ProofState, PropositionCloseError,
    PropositionIntroduction, PropositionKnownContext, PropositionMatchSplit, PropositionSplitError,
};
pub use obligations::{
    CheckedProposition, ClaimGoalError, ClaimGoalEvidence, ClaimResourceReceipt,
    ContractClosingGoal, FrontierObligation, FunctionOutcomeObligation, LetDefinition, LetWitness,
    OutcomeClaimGoals, OutcomeExecutionFacts, OutcomeGoal, OutcomeIdentity, OutcomeProofCore,
    OutcomeProofState, ProofObligation, PropositionObligation,
};
pub(crate) use obligations::{ContractClosingGoals, LiveAllocationObligation};
pub(crate) use storage::SharedValue;
#[cfg(any(test, feature = "test-support"))]
pub use storage::SharedVec;
pub use storage::{PersistentOrderedSet, PersistentSequence, PersistentVector};

#[cfg(any(test, feature = "test-support"))]
pub use facts::take_statement_priority_entries;
#[cfg(any(test, feature = "test-support"))]
pub use storage::measure_sequence_copies;
