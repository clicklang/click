//! Named program-value storage. Native lookups are selected compatibility
//! outputs; the map owns common roots and never exports an ambient environment.
use super::*;
#[cfg(test)]
use crate::kernel::ExecutionValue;
use crate::kernel::RetainedProgramValue;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct ProgramValueBindings(BTreeMap<String, RetainedProgramValue>);

impl ProgramValueBindings {
    pub(super) fn new() -> Self {
        Self::default()
    }
    pub(super) fn len(&self) -> usize {
        self.0.len()
    }
    pub(super) fn contains_key(&self, name: &str) -> bool {
        self.0.contains_key(name)
    }
    pub(super) fn get(&self, name: &str) -> Option<&ProgramValue> {
        self.0.get(name).map(RetainedProgramValue::old_form)
    }
    pub(super) fn get_retained(&self, name: &str) -> Option<&RetainedProgramValue> {
        self.0.get(name)
    }
    pub(super) fn insert(
        &mut self,
        name: String,
        value: ProgramValue,
    ) -> Option<RetainedProgramValue> {
        self.0.insert(name, value.into())
    }
    pub(super) fn insert_retained(
        &mut self,
        name: String,
        value: impl Into<RetainedProgramValue>,
    ) -> Option<RetainedProgramValue> {
        self.0.insert(name, value.into())
    }
    pub(super) fn remove(&mut self, name: &str) -> Option<RetainedProgramValue> {
        self.0.remove(name)
    }
    pub(super) fn retain(&mut self, mut keep: impl FnMut(&str) -> bool) {
        self.0.retain(|name, _| keep(name));
    }
    #[cfg(test)]
    pub(super) fn keys(&self) -> impl DoubleEndedIterator<Item = &String> + ExactSizeIterator {
        self.0.keys()
    }
    pub(super) fn into_retained(self) -> impl Iterator<Item = (String, RetainedProgramValue)> {
        self.0.into_iter()
    }
    pub(super) fn iter_retained(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&String, &RetainedProgramValue)> + ExactSizeIterator {
        self.0.iter()
    }
    pub(super) fn iter(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&String, &ProgramValue)> + ExactSizeIterator {
        self.0.iter().map(|(name, value)| (name, value.old_form()))
    }
    pub(super) fn values(
        &self,
    ) -> impl DoubleEndedIterator<Item = &ProgramValue> + ExactSizeIterator {
        self.0.values().map(RetainedProgramValue::old_form)
    }
}
impl FromIterator<(String, ProgramValue)> for ProgramValueBindings {
    fn from_iter<T: IntoIterator<Item = (String, ProgramValue)>>(values: T) -> Self {
        Self(
            values
                .into_iter()
                .map(|(name, value)| (name, value.into()))
                .collect(),
        )
    }
}
impl From<BTreeMap<String, ProgramValue>> for ProgramValueBindings {
    fn from(values: BTreeMap<String, ProgramValue>) -> Self {
        values.into_iter().collect()
    }
}
impl Extend<(String, ProgramValue)> for ProgramValueBindings {
    fn extend<T: IntoIterator<Item = (String, ProgramValue)>>(&mut self, values: T) {
        self.0
            .extend(values.into_iter().map(|(name, value)| (name, value.into())));
    }
}
impl IntoIterator for ProgramValueBindings {
    type Item = (String, ProgramValue);
    type IntoIter = std::iter::Map<
        std::collections::btree_map::IntoIter<String, RetainedProgramValue>,
        fn((String, RetainedProgramValue)) -> (String, ProgramValue),
    >;
    fn into_iter(self) -> Self::IntoIter {
        self.0
            .into_iter()
            .map(|(name, value)| (name, value.into_native_compat()))
    }
}
impl<'a> IntoIterator for &'a ProgramValueBindings {
    type Item = (&'a String, &'a ProgramValue);
    type IntoIter = std::iter::Map<
        std::collections::btree_map::Iter<'a, String, RetainedProgramValue>,
        fn((&'a String, &'a RetainedProgramValue)) -> (&'a String, &'a ProgramValue),
    >;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(|(name, value)| (name, value.old_form()))
    }
}
impl std::ops::Index<&str> for ProgramValueBindings {
    type Output = ProgramValue;
    fn index(&self, name: &str) -> &Self::Output {
        self.get(name).expect("program binding")
    }
}
impl std::ops::Index<&String> for ProgramValueBindings {
    type Output = ProgramValue;
    fn index(&self, name: &String) -> &Self::Output {
        &self[name.as_str()]
    }
}

impl<const N: usize> From<[(String, ProgramValue); N]> for ProgramValueBindings {
    fn from(values: [(String, ProgramValue); N]) -> Self {
        values.into_iter().collect()
    }
}
impl crate::kernel::NamedBindingMap<ProgramValue> for ProgramValueBindings {
    fn get_named(&self, name: &str) -> Option<&ProgramValue> {
        self.get(name)
    }
}

impl FromIterator<(String, RetainedProgramValue)> for ProgramValueBindings {
    fn from_iter<T: IntoIterator<Item = (String, RetainedProgramValue)>>(values: T) -> Self {
        Self(values.into_iter().collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{KernelTerm, KernelType, MachineBinaryOp, MachineIntegerType, Variable};

    #[test]
    fn retained_bindings_select_one_native_output_and_keep_handoff_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        let root = KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(996931));
        let other =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(996932));
        let mut values = ProgramValueBindings::new();
        values.insert_retained("chosen".into(), ExecutionValue::Shared(root.clone()));
        values.insert_retained("unrelated".into(), ExecutionValue::Shared(other.clone()));
        assert_eq!(values.get_retained("chosen").unwrap().root(), Some(&root));
        assert!(!root.has_cached_native_argument());
        assert!(!other.has_cached_native_argument());
        let copy = values.clone();
        assert_eq!(
            copy.get("chosen"),
            Some(&crate::kernel::test_terms::uint64_value(
                crate::kernel::test_terms::uint64_var(Variable(996931))
            ))
        );
        assert!(!other.has_cached_native_argument());
        assert_eq!(
            copy.get_retained("chosen")
                .unwrap()
                .clone()
                .into_value()
                .shared(),
            Some(&root)
        );
    }

    #[test]
    fn retained_program_values_preserve_native_call_forms_bits_and_metadata() {
        use crate::kernel::{
            AlgebraicTerm, AlgebraicTermNode, PureFunctionArgument, TypeParameterName,
            test_terms as t,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let values = [
            crate::kernel::test_terms::bool_literal_value(
                crate::kernel::MachineIntegerType::UInt8,
                2,
            ),
            crate::kernel::float32(crate::kernel::FloatWord::uint32_bits(0x7fc00123)),
            crate::kernel::float64(crate::kernel::FloatWord::uint64_bits(0x8000000000000000)),
            t::int32_value(t::written_mixed_call(
                MachineIntegerType::Int32,
                "retained_argument",
                vec![PureFunctionArgument::from(ProgramValue::uint64_literal(9))],
                crate::kernel::DeclaredResultType::int32(),
            )),
            ProgramValue::typed_pointer(
                Address::symbolic(Variable(996937)),
                ProgramType::Int32.ptr(),
            ),
            ProgramValue::Parameter(Box::new(AlgebraicTerm {
                algebraic_type: TypeParameterName::intern("RetainedArgumentT").algebraic_type(),
                node: AlgebraicTermNode::Variable(Variable(996938)),
            })),
            ProgramValue::Void,
        ];
        for value in values {
            let stored = RetainedProgramValue::from(value.clone());
            assert_eq!(stored.old_form(), &value);
            assert_eq!(format!("{:?}", stored.old_form()), format!("{value:?}"));
            assert_eq!(stored.clone(), RetainedProgramValue::from(value));
        }
    }

    #[test]
    fn calls_over_either_word_argument_form_are_one_stored_value() {
        use crate::kernel::{PureFunctionArgument, SharedMachineIntegerTerm};
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms as t;
        let word = t::uint32_var(Variable(996939));
        let call = |argument| {
            t::uint32_value(t::written_mixed_call(
                MachineIntegerType::UInt32,
                "retained_call_identity",
                vec![argument],
                crate::kernel::DeclaredResultType::int32(),
            ))
        };
        let a = call(PureFunctionArgument::from(t::uint32_value(word.clone())));
        let b = call(PureFunctionArgument::from(
            SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt32, word).unwrap(),
        ));
        assert_eq!(a, b);
        let stored_a = RetainedProgramValue::from(a.clone());
        let stored_b = RetainedProgramValue::from(b.clone());
        assert_eq!(stored_a, stored_b);
        assert_eq!(stored_a.old_form(), &a);
        assert_eq!(stored_b.old_form(), &b);
    }

    #[test]
    fn recorded_values_keep_native_naming_and_replace_loop_count_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let mut states = RecordedStates::new();
        let native = crate::kernel::test_terms::uint64_value(
            crate::kernel::test_terms::uint64_var(Variable(996933)),
        );
        states.record_call_result(7, Some(native.clone()));
        assert_eq!(states.call_results.get(&7), Some(&native.into()));
        let old = crate::kernel::Variable(996934);
        let new = crate::kernel::Variable(996935);
        states.record_loop_iterations(4, &crate::kernel::IntegerTerm::Variable(old));
        let copy = states.clone();
        assert_eq!(copy.loop_naming_iterations(old), Some(4));
        states.record_loop_iterations(4, &crate::kernel::IntegerTerm::Variable(new));
        assert_eq!(states.loop_naming_iterations(old), None);
        assert_eq!(states.loop_naming_iterations(new), Some(4));
        assert_eq!(copy.loop_naming_iterations(old), Some(4));
    }

    mod scaling_tests {
        use super::*;
        include!("../scaling_tests/surface/program_values.rs");
    }
}
