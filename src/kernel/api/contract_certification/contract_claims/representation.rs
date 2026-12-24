//! Induction over a checked, disjoint pair of byte ranges.
//!
//! The ordinary loop proof checks access, arithmetic and termination. Here
//! the abstract value carried by a byte is its source position. Only an
//! unchanged local can transport it. No numeric observation is required.
use super::*;
use crate::kernel::{BindingName, ProgramExpression as E, ProgramStatement as S};

fn variable(expression: &E, binding: &BindingName) -> bool {
    matches!(expression, E::Variable(name) if name == binding)
}

fn literal(expression: &E, value: u32) -> bool {
    matches!(expression, E::Value(_))
        && expression
            .machine_word(MachineIntegerType::Int32)
            .and_then(|word| word.word32_constant())
            == Some(value)
}

fn straight_line<'a>(statement: &'a S, visit: &mut impl FnMut(&'a S) -> bool) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    match statement {
        S::Seq(seq) => seq.iter().all(|child| straight_line(child, visit)),
        S::Skip => true,
        _ => visit(statement),
    }
}

/// One induction step. The only memory update allowed is the singleton
/// [i,i+1). This frames [0,i) and the complete source view, so joining
/// the stored fragment to the prefix proves the next head.
fn preserves_prefix(body: &S, dst: &BindingName, src: &BindingName, i: &BindingName) -> bool {
    let mut temporary = None;
    let mut holds_fragment = false;
    let mut stored = false;
    straight_line(body, &mut |statement| {
        let fragment = |value: &E| match value {
            E::Index(base, index) => variable(base, src) && variable(index, i),
            E::Variable(name) => holds_fragment && temporary == Some(name),
            _ => false,
        };
        match statement {
            S::Declare {
                name,
                program_type,
                initializer: None,
                volatile: false,
                zero_fill: None,
                ..
            } if *program_type == ProgramType::UInt8
                && temporary.is_none()
                && name.local_id().is_some() =>
            {
                temporary = Some(name.binding());
                true
            }
            S::Assign {
                name, expression, ..
            } if temporary == Some(name) => {
                holds_fragment = fragment(expression);
                holds_fragment
            }
            S::Store {
                pointer: E::Add(base, index),
                value,
            } if !stored && variable(base, dst) && variable(index, i) && fragment(value) => {
                stored = true;
                true
            }
            _ => false,
        }
    }) && stored
}

impl ProgramFunction {
    /// Resolve the written invariant to the one supported induction goal.
    /// This grants no fact. Contract closing proves the goal from the body
    /// using lexical binding identities, even for an implicit invariant.
    pub fn select_representation_prefix(
        &self,
        current_loop: &S,
        [left, right, end]: &[String; 3],
    ) -> Result<(), &'static str> {
        let effect = self
            .contract_interface()
            .representation_copy
            .ok_or("representation invariant requires a representation postcondition")?;
        if !effect.requires_initialized {
            return Err("a byte loop requires initialized(source[0..count])");
        }
        let index = match current_loop {
            S::Loop { test, .. } => match test.entry_condition() {
                Some(E::LessThan(index, _)) => Some(index.as_ref()),
                _ => None,
            },
            _ => None,
        };
        let Some(E::Variable(i)) = index else {
            return Err(
                "representation invariant needs a loop index with an exclusive upper bound",
            );
        };
        let dst = self.parameters()[effect.destination_argument].name();
        let src = self.parameters()[effect.source_argument].name();
        if i.source_spelling() != Some(end.as_str())
            || !((left == dst && right == src) || (left == src && right == dst))
        {
            return Err("representation invariant must name the copied ranges and loop index");
        }
        Ok(())
    }

    pub(super) fn representation_prefix(
        &self,
        effect: RepresentationCopyEffect,
    ) -> Option<&BindingName> {
        if !effect.requires_initialized {
            return None;
        }
        let parameter = |index: usize| self.parameters()[index].binding_name();
        let dst = parameter(effect.destination_argument);
        let src = parameter(effect.source_argument);
        let count = parameter(effect.bytes_argument);
        let mut steps = Vec::with_capacity(4);
        if !straight_line(self.body(), &mut |s| {
            steps.push(s);
            steps.len() <= 4
        }) {
            return None;
        }
        // Empty prefix at entry. The pure pre-test and unit update make
        // the first failed guard exactly i == count, including count == 0.
        let [
            S::Declare {
                name,
                program_type,
                initializer: None,
                volatile: false,
                zero_fill: None,
                ..
            },
            S::Assign {
                name: assigned,
                expression,
                ..
            },
            S::Loop {
                test,
                update: Some(update),
                body,
                backedge_target: None,
                natural_exit_target: None,
                ..
            },
            S::Return(E::Value(_) | E::Variable(_)),
        ] = steps.as_slice()
        else {
            return None;
        };
        let i = name.binding();
        let E::LessThan(index, bound) = test.entry_condition()? else {
            return None;
        };
        let S::Assign {
            name: updated,
            expression: E::Add(old, step),
            ..
        } = update.as_ref()
        else {
            return None;
        };
        (*program_type == ProgramType::UInt64
            && i.local_id().is_some()
            && assigned == i
            && literal(expression, 0)
            && variable(index, i)
            && variable(bound, count)
            && updated == i
            && variable(old, i)
            && literal(step, 1)
            && preserves_prefix(body, dst, src, i))
        .then_some(i)
    }
}
