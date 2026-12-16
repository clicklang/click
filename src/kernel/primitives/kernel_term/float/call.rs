//! Typed Click calls preserve their exact native argument carrier forms.
use super::*;

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct KernelFloatCall {
    pub(crate) format: KernelFloatType,
    pub(crate) name: String,
    pub(crate) arguments: Vec<KernelTerm>,
    pub(crate) shared_machine_arguments: Vec<Option<SharedMachineIntegerTerm>>,
}
impl KernelFloatCall {
    pub(crate) fn into_term(self) -> KernelTerm {
        KernelTerm::intern(
            KernelType::Program(self.format.program_type()),
            KernelTermNode::FloatCall(self),
        )
    }
}
impl KernelTerm {
    pub(crate) fn float_call(
        format: KernelFloatType,
        name: String,
        arguments: Vec<(Self, Option<SharedMachineIntegerTerm>)>,
    ) -> Self {
        let (arguments, shared_machine_arguments) = arguments.into_iter().unzip();
        KernelFloatCall {
            format,
            name,
            arguments,
            shared_machine_arguments,
        }
        .into_term()
    }
}

impl<'a> FloatOperandView<'a> {
    /// A float-valued Click call's name and its retained argument terms.
    pub(crate) fn call(self) -> Option<(&'a str, &'a [KernelTerm])> {
        let Self::Shared(root) = self;
        let KernelTermNode::FloatCall(call) = root.node() else {
            return None;
        };
        Some((&call.name, &call.arguments))
    }

    pub(crate) fn is_call(self) -> bool {
        match self {
            Self::Shared(root) => matches!(root.node(), KernelTermNode::FloatCall(_)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exporting_a_float_call_retains_each_selected_argument() {
        let _session = crate::kernel::VerificationSession::enter();
        let narrow = KernelFloatType::Float32;
        let wide = KernelFloatType::Float64;
        let opaque = KernelTerm::opaque_float_call(narrow, "opaque".into(), vec![]);
        let nested = KernelTerm::float_call(wide, "child".into(), vec![(opaque.clone(), None)]);
        let outer = KernelTerm::float_call(
            wide,
            "parent".into(),
            vec![(opaque.clone(), None), (nested.clone(), None)],
        );
        let exports = KernelTermExport::float_export_count();
        let result = round_trip_float(&outer);
        let ("parent", [first, second]) = FloatOperandView::Shared(&result).call().unwrap() else {
            panic!("floating result");
        };
        let (ProgramValue::Float32(first), ProgramValue::Float64(second)) = (
            KernelTermExport::float(first).unwrap(),
            KernelTermExport::float(second).unwrap(),
        ) else {
            panic!("mixed-width floating arguments");
        };
        assert_eq!(first.root().id(), opaque.id());
        assert_eq!(second.root().id(), nested.id());
        for argument in [&opaque, &nested] {
            assert!(argument.program_value_output().is_none());
            assert!(!argument.has_cached_native_argument());
            assert!(!argument.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::float_export_count(), exports);
    }

    #[test]
    fn float_calls_preserve_exact_argument_carriers_and_nested_structure() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            use crate::kernel::test_terms::{
                int32_add, int32_literal, int32_value, int32_variable,
            };
            let integer = int32_add(int32_variable(1008200), int32_literal(1));
            let arguments = [
                PureFunctionArgument::from(int32_value(integer.clone())),
                PureFunctionArgument::from(
                    SharedMachineIntegerTerm::from_shared(
                        MachineIntegerType::Int32,
                        integer.clone(),
                    )
                    .unwrap(),
                ),
                PureFunctionArgument::from(int32_value(int32_add(
                    int32_literal(1),
                    int32_variable(1008200),
                ))),
            ];
            let roots = arguments.map(|argument| {
                let seed = KernelTerm::float_call(
                    format,
                    "float_seed".into(),
                    vec![
                        (
                            KernelFloatType::Float32
                                .written_literal(MachineIntegerType::UInt32, 0x7fc00123),
                            None,
                        ),
                        (
                            KernelFloatType::Float64.literal_from_bits(0x8000000000000000),
                            None,
                        ),
                    ],
                );
                let expected = vec![
                    argument,
                    PureFunctionArgument::from(format.retain(seed.clone())),
                ];
                let declared =
                    DeclaredResultType::declared(KernelType::Program(format.program_type()));
                let root = WrittenWordSlot::mixed_call(
                    "float_result".into(),
                    expected.clone(),
                    declared.clone(),
                )
                .numeric_operand(format.program_type());
                let (name, children) = FloatOperandView::Shared(&root).call().unwrap();
                assert_eq!(name, "float_result");
                assert_eq!(children.len(), 2);
                assert!(matches!(root.node(), KernelTermNode::FloatCall(_)));
                assert!(matches!(
                    root.children()[1].node(),
                    KernelTermNode::FloatCall(_)
                ));
                assert_eq!(root.children()[1].id(), seed.id());
                let restored = round_trip_float(&root);
                let KernelTermNode::FloatCall(call) = restored.node() else {
                    panic!("float call output")
                };
                assert_eq!(call.name, "float_result");
                assert_eq!(
                    DeclaredResultType::declared(restored.ty().clone()),
                    declared
                );
                assert_eq!(call.shared_machine_arguments.len(), expected.len());
                for ((selected, carrier), expected) in call
                    .arguments
                    .iter()
                    .zip(&call.shared_machine_arguments)
                    .zip(&expected)
                {
                    match (carrier, expected) {
                        (
                            Some(actual),
                            PureFunctionArgument::SharedMachine(
                                crate::kernel::MachineCallArgument(expected),
                            ),
                        ) => {
                            assert_eq!(actual, expected);
                            assert_eq!(actual.producer(), expected.producer());
                            assert_eq!(selected, expected.producer());
                            assert!(!actual.has_boxed_operand());
                        }
                        (None, crate::kernel::program_argument!(expected)) => {
                            let actual = crate::kernel::ExecutionValue::Shared(selected.clone())
                                .try_into_native()
                                .unwrap();
                            assert_eq!(&actual, expected);
                            assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
                        }
                        _ => panic!("changed argument carrier"),
                    }
                }
                assert!(
                    FloatOperandView::Shared(&root)
                        .syntax_equal(FloatOperandView::Shared(&restored))
                );
                root
            });
            assert_eq!(roots[0], roots[1]);
            assert!(
                FloatOperandView::Shared(&roots[0])
                    .syntax_equal(FloatOperandView::Shared(&roots[1]))
            );
            assert_ne!(roots[0], roots[2]);
            assert!(
                !FloatOperandView::Shared(&roots[2])
                    .syntax_equal(FloatOperandView::Shared(&roots[1]))
            );
        }
    }
}
