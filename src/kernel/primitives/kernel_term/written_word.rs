//! Written machine inputs whose argument formats need not be known.
use super::*;
use std::sync::OnceLock;

#[derive(Debug)]
pub(super) enum WrittenWordInput {
    Word(OldMachineTerm),
    Call {
        name: String,
        slots: Box<[WrittenWordSlot]>,
        native: OnceLock<OldMachineTerm>,
    },
}

impl WrittenWordInput {
    pub(super) fn new(word: OldMachineTerm) -> Self {
        match word {
            OldMachineTerm::PureFunctionApplication { name, arguments } => Self::Call {
                name,
                slots: arguments.into_iter().map(WrittenWordSlot::new).collect(),
                native: OnceLock::new(),
            },
            word => Self::Word(word),
        }
    }

    pub(super) fn call(&self) -> Option<(&str, &[WrittenWordSlot])> {
        match self {
            Self::Call { name, slots, .. } => Some((name, slots)),
            Self::Word(_) => None,
        }
    }

    /// Only a caller that requests the whole legacy word needs this output.
    pub(super) fn value(&self) -> &OldMachineTerm {
        match self {
            Self::Word(word) => word,
            Self::Call {
                name,
                slots,
                native,
            } => native.get_or_init(|| OldMachineTerm::PureFunctionApplication {
                name: name.clone(),
                arguments: slots.iter().map(|slot| slot.word().clone()).collect(),
            }),
        }
    }
}

#[derive(Debug)]
pub(crate) enum WrittenWordSlot {
    Variable(Variable, OnceLock<OldMachineTerm>),
    Read(WrittenMachineRead, OnceLock<OldMachineTerm>),
    Other(OldMachineTerm),
}

impl WrittenWordSlot {
    fn new(word: OldMachineTerm) -> Self {
        if let OldMachineTerm::Variable(variable) = word {
            return Self::Variable(variable, OnceLock::new());
        }
        match WrittenMachineRead::from_word(word) {
            Ok(read) => Self::Read(read, OnceLock::new()),
            Err(other) => Self::Other(other),
        }
    }

    pub(crate) fn word(&self) -> &OldMachineTerm {
        crate::instrumentation::record_deterministic_work(1);
        match self {
            Self::Variable(variable, word) => {
                word.get_or_init(|| OldMachineTerm::Variable(*variable))
            }
            Self::Read(read, word) => word.get_or_init(|| read.clone().into_word()),
            Self::Other(word) => word,
        }
    }
}

impl KernelTermNode {
    pub(crate) fn written_word_slots(&self) -> Option<(&str, &[WrittenWordSlot])> {
        let input = match self {
            KernelTermNode::WrittenMachine(KernelWrittenMachine {
                source: WrittenMachineSource::Expression { value, .. },
                ..
            }) => value,
            KernelTermNode::ImportedScalar(KernelImportedScalar {
                source: ImportedScalarSource::Exact(value) | ImportedScalarSource::Observed(value),
                ..
            }) => value,
            _ => return None,
        };
        input.call()
    }
}
