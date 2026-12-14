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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::KernelTermImport;

    #[test]
    fn common_match_dependencies_preserve_widths_and_opaque_refusals() {
        use crate::kernel::{KernelTermExport, MachineIntegerType as Ty};
        let _session = crate::kernel::VerificationSession::enter();
        let current = SymbolicMemory::new();
        let memory = crate::kernel::intern_memory_ref(&current);
        let address = Address::symbolic(Variable(991901));
        let point = ProgramPoint::at(&memory);
        let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![
            AlgebraicValueType::Integer,
        ]));
        let binding = KernelTerm::variable(KernelType::Integer, Variable(2));
        for format in [Ty::Int32, Ty::UInt64] {
            let read =
                KernelTerm::scalar_read_descriptor(format, &point, &address, LoadKind::Bits64)
                    .unwrap();
            let declared = crate::kernel::DeclaredResultType::declared(KernelType::Program(
                format.program_type(),
            ));
            let opaque = crate::kernel::test_terms::click_call("opaque", vec![], declared);
            let application = opaque
                .captured_machine_application()
                .expect("selected call");
            assert!(!application.has_native_call_output());
            let exports = KernelTermExport::machine_export_count();
            for (body, refused) in [(read.clone(), false), (opaque.clone(), true)] {
                let common = KernelMatch::test_arm(
                    scrutinee.clone(),
                    vec![binding.clone()],
                    Default::default(),
                    body,
                );
                for width in [None, Some(4), Some(8)] {
                    let mut actual = Vec::new();
                    let result =
                        MemoryLoadCollector::new(&current, &mut actual).matched(&common, width);
                    if refused {
                        assert_eq!(
                            result.unwrap_err(),
                            "opaque Click function may hide a current memory load"
                        );
                        assert!(actual.is_empty());
                    } else {
                        result.unwrap();
                        assert_eq!(actual, [(address.clone(), 8)]);
                    }
                }
            }
            assert!(!read.has_cached_machine_leaf());
            assert!(!opaque.has_exported_machine_leaf());
            assert!(!application.has_native_call_output());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/assumptions/retained_matches.rs");
}
