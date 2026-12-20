//! Lift one selected word equality through mathematical observations.
//! The arithmetic between observations uses the ordinary structural walk.
//! A machine endpoint and a registered load keep the narrower reading
//! admitted by this rule. The rule never promotes a narrow observation to
//! equality of the complete producer.
use super::*;
use crate::kernel::primitives::structure::{
    BindingStack, Head, Operation, Step, Visits, WalkError, WalkResult,
};
use crate::kernel::proof::term_rewrite::{RewriteRefusal, TermRewrite};

struct Observations<'a> {
    operands: (&'a KernelTerm, &'a KernelTerm),
    // A comparison's sides may share subexpressions. Keep the memo local
    // to this equality. Scopes are handled by the selected leaf's owner.
    rewritten: crate::id_hash::U64Map<KernelTerm>,
}

pub(super) fn rewrite_pair(
    pair: &[SharedIntegerTerm; 2],
    operands: (&KernelTerm, &KernelTerm),
) -> Result<[SharedIntegerTerm; 2], AtomicRewriteRefusal> {
    let mut walk = Observations {
        operands,
        rewritten: Default::default(),
    };
    let mut operand = |input: &SharedIntegerTerm| {
        input
            .root()
            .fold_scoped(&mut walk)
            .map(SharedIntegerTerm::from_root)
            .map_err(|error| {
                AtomicRewriteRefusal::Refused(
                    match error {
                        WalkError::Work => {
                            "`rewrite` exhausted its work budget while rewriting Integer terms"
                        }
                        _ => "`rewrite` cannot substitute this equality in the Integer expression",
                    }
                    .into(),
                )
            })
    };
    Ok([operand(&pair[0])?, operand(&pair[1])?])
}

impl Operation for Observations<'_> {
    type Value = KernelTerm;

    fn visits(&self) -> Visits {
        Visits::Intrinsic
    }

    fn intrinsic_cache(&mut self) -> Option<&mut crate::id_hash::U64Map<KernelTerm>> {
        Some(&mut self.rewritten)
    }

    fn enter(&mut self, term: &KernelTerm, _: &BindingStack) -> WalkResult<Step<KernelTerm>> {
        let (from, to) = self.operands;
        let root = match term.node().layer().head {
            Head::Integer(_) => return Ok(Step::Descend),
            Head::Variable(_) | Head::Atom => term.clone(),
            Head::Observe(format) => {
                let machine = term
                    .exact_shared_integer_observation()
                    .ok_or(WalkError::Opaque)?;
                let input = machine.producer();
                let output = shared::rewrite(input, from, to).ok_or(WalkError::Work)?;
                if output == *input {
                    term.clone()
                } else {
                    // This conversion is the cited word's numeric observation.
                    // A rewritten literal has the ordinary Integer value.
                    let observed = SharedMachineIntegerTerm::observe_shared(format, output)
                        .ok_or(WalkError::Invalid)?;
                    SharedIntegerTerm::from(
                        observed
                            .operand_view()
                            .observe(format)
                            .unwrap_or_else(|| IntegerTerm::Machine(observed.clone())),
                    )
                    .into_root()
                }
            }
            Head::Call(_) if let Some(call) = term.captured_machine_application() => {
                match rewrite_integer_application(call, from, to) {
                    Some(next) if next.payload_id() != call.payload_id() => {
                        SharedIntegerTerm::from(IntegerTerm::PureFunctionApplication(next))
                            .into_root()
                    }
                    _ => term.clone(),
                }
            }
            Head::Fold(fold) if fold.index != KernelFoldIndex::Integer => {
                // Only the two machine endpoints are exposed by this bridge.
                // Preserve the original declarations, seed and body.
                let mut args = fold.arguments.clone();
                for endpoint in &mut args[..2] {
                    *endpoint = shared::rewrite(endpoint, from, to).ok_or(WalkError::Work)?;
                }
                term.rebuild(args.into()).ok_or(WalkError::Invalid)?
            }
            Head::If | Head::Fold(_) | Head::Match(_) | Head::Call(_) => {
                let mut rewrite = TermRewrite::for_bits_checked(from, to);
                let result = rewrite.integer_value(&SharedIntegerTerm::from_root(term.clone()));
                match rewrite.refusal() {
                    Some(RewriteRefusal::WorkExhausted) => return Err(WalkError::Work),
                    Some(RewriteRefusal::UnsupportedScope) => return Err(WalkError::Opaque),
                    None => result.into_root(),
                }
            }
            _ => return Err(WalkError::Invalid),
        };
        Ok(Step::Done(root))
    }

    fn finish(
        &mut self,
        term: &KernelTerm,
        _: &BindingStack,
        inputs: Vec<KernelTerm>,
    ) -> WalkResult<KernelTerm> {
        term.rebuild(inputs).ok_or(WalkError::Invalid)
    }
}
