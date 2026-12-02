//! Written machine inputs whose argument formats need not be known.
use super::*;
use std::sync::OnceLock;

#[derive(Debug)]
pub(super) enum WrittenWordInput {
    Word(WrittenWordSlot),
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
            word => Self::Word(WrittenWordSlot::new(word)),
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
            Self::Word(slot) => slot.written(),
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
    Literal(KernelTerm, OnceLock<OldMachineTerm>),
    SharedLeaf(SharedMachineLeaf, OnceLock<OldMachineTerm>),
    Count(SharedPureApplication, OnceLock<OldMachineTerm>),
    Read(WrittenMachineRead, OnceLock<OldMachineTerm>),
    Other(OldMachineTerm),
}

impl WrittenWordSlot {
    fn new(word: OldMachineTerm) -> Self {
        match word {
            OldMachineTerm::Variable(variable) => Self::Variable(variable, OnceLock::new()),
            OldMachineTerm::Constant { format, bits } => Self::Literal(
                KernelTerm::written_machine_literal(format, bits),
                OnceLock::new(),
            ),
            OldMachineTerm::SharedLeaf(leaf) => Self::SharedLeaf(leaf, OnceLock::new()),
            OldMachineTerm::PureApplicationCount(call) => Self::Count(call, OnceLock::new()),
            other => match WrittenMachineRead::from_word(other) {
                Ok(read) => Self::Read(read, OnceLock::new()),
                Err(other) => Self::Other(other),
            },
        }
    }

    pub(crate) fn word(&self) -> &OldMachineTerm {
        crate::instrumentation::record_deterministic_work(1);
        self.written()
    }

    fn written(&self) -> &OldMachineTerm {
        match self {
            Self::Literal(root, word) => {
                word.get_or_init(|| root.written_machine_atom().expect("literal slot"))
            }
            Self::SharedLeaf(leaf, word) => {
                word.get_or_init(|| OldMachineTerm::SharedLeaf(leaf.clone()))
            }
            Self::Count(call, word) => {
                word.get_or_init(|| OldMachineTerm::PureApplicationCount(call.clone()))
            }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::execution_value::storage_keys::ScalarStorageKey;

    #[test]
    fn unsized_slot_keys_preserve_written_atoms_without_materializing_the_call() {
        let _session = crate::kernel::VerificationSession::enter();
        let make_call = |format, bits, id| OldMachineTerm::PureFunctionApplication {
            name: "unsized_atoms".into(),
            arguments: vec![
                OldMachineTerm::Variable(Variable(997531)),
                OldMachineTerm::Constant { format, bits },
                KernelTerm::thread_handle(ThreadHandleId(id))
                    .retained_machine_leaf()
                    .unwrap(),
                OldMachineTerm::PureApplicationCount(SharedPureApplication::intern(
                    "n".into(),
                    vec![],
                )),
            ],
        };
        let format = MachineIntegerType::UInt8;
        let original = make_call(format, 0x101, 23);
        let root = KernelTerm::owned_written_machine_operand(format, original.clone());
        let key = root.scalar_storage_key();
        assert_eq!(key, ScalarStorageKey::native(&original));
        for other in [
            make_call(MachineIntegerType::Int8, 0x101, 23),
            make_call(format, 1, 23),
            make_call(format, 0x101, 24),
        ] {
            assert_ne!(key, ScalarStorageKey::native(&other));
        }
        let (_, slots) = root.node().written_word_slots().unwrap();
        let [
            _,
            WrittenWordSlot::Literal(literal_root, literal),
            WrittenWordSlot::SharedLeaf(leaf, handle),
            WrittenWordSlot::Count(_, count),
        ] = slots
        else {
            panic!("expected distinct unsized word slots");
        };
        assert!(literal.get().is_none() && handle.get().is_none() && count.get().is_none());
        let OldMachineTerm::SharedLeaf(selected) = slots[2].word() else {
            panic!("thread handle");
        };
        assert_eq!(selected.root().id(), leaf.root().id());
        assert!(literal.get().is_none() && count.get().is_none());
        let view = MachineOperandView::Shared(literal_root);
        assert_eq!(view.written_literal_bits(), Some((format, 0x101)));
        assert!(view.written_literal().is_none());
        assert_ne!(*literal_root, KernelTerm::machine_word(format, 1));
        assert_eq!(
            slots[1].word().written_literal_bits(),
            Some((format, 0x101))
        );
        assert!(slots[1].word().as_machine_constant().is_none());
        assert!(count.get().is_none());
        assert_eq!(root.retained_machine_input(), Some(&original));
    }
}
