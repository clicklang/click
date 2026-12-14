//! Current-memory dependencies of selected common match operands. Declarations
//! keep their native typed-value widths; arm bodies keep the caller's width.
use super::*;
use crate::kernel::{KernelMatch, KernelType};

impl MemoryLoadCollector<'_> {
    pub(super) fn matched(
        &mut self,
        matched: &KernelMatch,
        width: Option<u32>,
    ) -> Result<(), String> {
        let mut pending = Vec::new();
        pending.push((&matched.arguments[0], None));
        for (arm, body) in matched.arms.iter().zip(&matched.arguments[1..]) {
            for binding in &arm.bindings {
                let width = match binding.ty() {
                    KernelType::Program(ty) => Some(ty.byte_width()),
                    _ => None,
                };
                pending.push((binding, width));
            }
            pending.push((body, width));
        }
        pending.reverse();
        self.common(pending)
    }
}

// TODO(M5-delete): these tests compare the retained walks with the written
// collectors in assumptions.rs (`MemoryLoadCollector::bitvector`); they become
// direct assertions when those collectors are deleted with that file's PR.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::KernelTermImport;

    #[test]
    fn common_match_dependencies_preserve_widths_and_opaque_refusals() {
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            for opaque in [false, true] {
                let _session = crate::kernel::VerificationSession::enter();
                let current = SymbolicMemory::new();
                let memory = intern_memory_ref(&current);
                let read = OldMachineTerm::read_named(
                    ProgramPoint::at(&memory),
                    Box::new(Address::symbolic(Variable(991901))),
                    LoadKind::Bits64,
                );
                let body = if opaque {
                    OldMachineTerm::ClickFunctionApplication {
                        name: "opaque".into(),
                        arguments: vec![],
                        declared: crate::kernel::DeclaredResultType::int32(),
                    }
                } else {
                    read
                };
                let native = OldMachineTerm::AlgebraicMatch {
                    scrutinee: Box::new(KernelMatch::test_scrutinee(vec![
                        AlgebraicValueType::Integer,
                    ])),
                    arms: vec![AlgebraicBitvectorMatchArm {
                        variant: "Arm".into(),
                        binding_names: Default::default(),
                        bindings: vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(2)))],
                        body,
                    }],
                };
                let common =
                    KernelMatch::import_machine(&mut KernelTermImport::default(), format, &native)
                        .unwrap();
                for width in [None, Some(4), Some(8)] {
                    let mut expected = Vec::new();
                    let old =
                        MemoryLoadCollector::new(&current, &mut expected).bitvector(&native, width);
                    let mut actual = Vec::new();
                    let new =
                        MemoryLoadCollector::new(&current, &mut actual).matched(&common, width);
                    assert_eq!(new, old, "format={format:?}, width={width:?}");
                    assert_eq!(actual, expected, "format={format:?}, width={width:?}");
                }
            }
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/assumptions/retained_matches.rs");
}
