//! The fresh-name ceiling reserves both occurrences and declarations.
//! Scope changes do not affect a maximum, so one intrinsic summary per
//! root also covers shared bodies and their different outer scopes.
use super::*;
use crate::kernel::primitives::structure::{
    BindingStack, Bindings, Operation, Step, Visits, WalkError, WalkResult,
};

impl RetainedIntegerScopeSummaries {
    pub(crate) fn maximum(&mut self, root: &KernelTerm) -> Option<u64> {
        root.fold_scoped(self).ok().map(|summary| summary.max)
    }

    fn completed(result: IntegerScopeSummary) -> WalkResult<IntegerScopeSummary> {
        if crate::instrumentation::checked_collection_exhausted() {
            return Err(WalkError::Work);
        }
        Ok(result)
    }
}

impl Operation for RetainedIntegerScopeSummaries {
    type Value = IntegerScopeSummary;

    fn visits(&self) -> Visits {
        Visits::Intrinsic
    }

    fn intrinsic_cache(&mut self) -> Option<&mut crate::id_hash::U64Map<IntegerScopeSummary>> {
        Some(&mut self.retained)
    }

    fn checkpoint(&mut self, _: usize) -> WalkResult<()> {
        if checked_collection_checkpoint() {
            Err(WalkError::Work)
        } else {
            Ok(())
        }
    }

    fn enter(
        &mut self,
        term: &KernelTerm,
        _: &BindingStack,
    ) -> WalkResult<Step<IntegerScopeSummary>> {
        use crate::kernel::primitives::structure::{Head, Payload as P, PointerSource, Read};
        let native = &mut self.native;
        let summary = match term.node().layer().head {
            Head::Variable(name) => match term.ty() {
                KernelType::Algebraic(_) => IntegerScopeSummary::default(),
                KernelType::Program(_) => machine_variable_scope_summary(&name, native),
                _ => IntegerScopeSummary::integer_variable(name),
            },
            Head::Input(input) => match input {
                P::ApplicationCount(application) => {
                    shared_application_scope_summary(application, native)
                }
                P::Observation
                | P::WrittenWord
                | P::ImportedScalar
                | P::Read(Read::Integer(crate::kernel::IntegerReadForm::Slot(..))) => {
                    word_input_scope_summary(term, native)
                }
                P::Descriptor if let Some(slot) = term.written_scalar_slot() => {
                    scalar_scope_summary(slot, native)
                }
                P::Descriptor => collect_scope_summary_in_argument(
                    term.written_argument().ok_or(WalkError::Opaque)?,
                    native,
                ),
                P::Read(read) => {
                    retained_pointers::address_scope_summary(read.parts(term.ty()).1, native)
                }
                P::Address(address) => retained_pointers::address_scope_summary(address, native),
                P::Pointer(_, PointerSource::Read { address, .. }) => {
                    let mut summary = retained_pointers::equality_scope_summary(term, native);
                    summary.merge(retained_pointers::address_scope_summary(address, native));
                    summary
                }
                P::Pointer(..)
                | P::PointerEquality(_)
                | P::AddressEquality(_)
                | P::OffsetEquality(_) => retained_pointers::equality_scope_summary(term, native),
            },
            _ => return Ok(Step::Descend),
        };
        Self::completed(summary).map(Step::Done)
    }

    fn finish(
        &mut self,
        term: &KernelTerm,
        _: &BindingStack,
        inputs: Vec<IntegerScopeSummary>,
    ) -> WalkResult<IntegerScopeSummary> {
        let mut result = IntegerScopeSummary::default();
        for (slot, input) in term.node().layer().slots().zip(inputs) {
            result.merge(input);
            match slot.bindings {
                Some(Bindings::Fold(fold)) => {
                    result.reserve(fold.accumulator);
                    result.reserve(fold.item);
                }
                Some(Bindings::Arm(arm)) => {
                    for binding in &arm.bindings {
                        result.merge(binding.fold_scoped(self)?);
                    }
                }
                None => {}
            }
        }
        Self::completed(result)
    }
}

pub(super) fn selected_summary(
    root: &KernelTerm,
    native: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    let mut selected = RetainedIntegerScopeSummaries {
        retained: Default::default(),
        native: std::mem::take(native),
    };
    let result = root.fold_scoped(&mut selected);
    *native = selected.native;
    match result {
        Ok(summary) => summary,
        Err(WalkError::Work) if crate::instrumentation::checked_collection_exhausted() => {
            IntegerScopeSummary::default()
        }
        Err(err) => unreachable!("unclassified scope input: {err:?}"),
    }
}
