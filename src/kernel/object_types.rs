//! Object-type requirements belong to declarations. Pointer origins only
//! transfer existing evidence through checked returns, matches and words.
use super::effective_type;
use super::prelude::*;
use std::sync::Arc;

pub(super) fn nominal_class(class: &effective_type::CAccessClass) -> bool {
    use effective_type::{CAccessClass, CPointeeBase};
    matches!(
        class,
        CAccessClass::Struct(_)
            | CAccessClass::Pointer {
                base: CPointeeBase::Struct(_),
                ..
            }
    )
}

/// An explicit domain receipt from a checked logical call. Its typed value
/// is indexed like other admitted pointer evidence; opaque application nodes
/// supply no evidence. The class is visible in the ordinary fact printer.
pub(super) fn checked_call_type_fact(
    value: &ProgramValue,
    class: &effective_type::CAccessClass,
) -> Proposition {
    Proposition::Predicate {
        name: object_type_predicate_name(class),
        arguments: vec![Term::ProgramValue((value.clone()).into())],
    }
}

/// The predicate name of the fact that the object `p` points to is of
/// `class`: `object_type[T]` for the C type `T` of `class`, written
/// `is_a<T>(p)` in Surface.
pub fn object_type_predicate_name(class: &effective_type::CAccessClass) -> String {
    format!("object_type[{}]", object_class_spelling(class))
}

/// Whether `name` is an [`object_type_predicate_name`].
pub fn is_object_type_predicate_name(name: &str) -> bool {
    object_type_predicate_spelling(name).is_some()
}

/// The C type an [`object_type_predicate_name`] names.
pub fn object_type_predicate_spelling(name: &str) -> Option<&str> {
    name.strip_prefix("object_type[")?.strip_suffix(']')
}

/// The object class an [`object_type_predicate_name`] names, when it is
/// one `is_a<T>(p)` can write: `struct S`, or a pointer to one, `struct
/// S*`. The struct's identity is its tag, so the class is known without its
/// layout.
pub fn object_type_predicate_class(name: &str) -> Option<effective_type::CAccessClass> {
    use effective_type::{CAccessClass, CPointeeBase, CStructClass};
    let spelling = object_type_predicate_spelling(name)?;
    let without_stars = spelling.trim_end_matches('*');
    let depth = spelling.len() - without_stars.len();
    let tag = without_stars.strip_prefix("struct ")?;
    if tag.is_empty() || !tag.chars().all(|c| c == '_' || c.is_ascii_alphanumeric()) {
        return None;
    }
    let class = CStructClass::opaque(tag);
    Some(if depth == 0 {
        CAccessClass::Struct(class)
    } else {
        CAccessClass::Pointer {
            base: CPointeeBase::Struct(class),
            depth,
        }
    })
}

/// The C type of an object class: `struct S`, or a pointer to one,
/// `struct S*`. A class with no C spelling keeps the kernel's.
pub fn object_class_spelling(class: &effective_type::CAccessClass) -> String {
    use effective_type::{CAccessClass, CPointeeBase};
    match class {
        CAccessClass::Struct(class) => format!("struct {}", class.tag()),
        CAccessClass::Pointer {
            base: CPointeeBase::Struct(class),
            depth,
        } => format!("struct {}{}", class.tag(), "*".repeat(*depth)),
        other => other.to_string(),
    }
}

/// Whether `fact` is a receipt made by [`checked_call_type_fact`].
pub fn is_checked_call_type_fact(fact: &Proposition) -> bool {
    matches!(
        fact,
        Proposition::Predicate { name, arguments }
            if arguments.len() == 1 && is_object_type_predicate_name(name)
    )
}

fn origin_fingerprint(scope: u64, parameter: usize) -> u64 {
    let mut hash = std::collections::hash_map::DefaultHasher::new();
    std::hash::Hash::hash(&(scope, parameter), &mut hash);
    std::hash::Hasher::finish(&hash)
}

impl ObjectTypeEvidence {
    /// Every possible non-null source must support the same object class.
    /// Keep the premises of all such sources. A missing or untyped source
    /// cannot establish either a class or that the result is always null.
    pub(super) fn common_origin<'a>(
        mut class: Option<Self>,
        alternatives: impl IntoIterator<Item = Option<&'a SharedPointer>>,
    ) -> (bool, Option<Self>) {
        for pointer in alternatives {
            crate::instrumentation::record_deterministic_work(1);
            let Some(pointer) = pointer else {
                return (false, None);
            };
            if pointer.node().address.is_null() {
                continue;
            }
            let Some(origin) = pointer.object_origin_evidence() else {
                return (false, None);
            };
            class = Some(match class {
                Some(current) if current.class != origin.class => return (false, None),
                Some(current) if current.premises.len() < origin.premises.len() => {
                    origin.clone().merge(&current)
                }
                Some(current) => current.merge(origin),
                None => origin.clone(),
            });
        }
        (class.is_none(), class)
    }

    pub(super) fn parameter(
        class: effective_type::CAccessClass,
        parameter: usize,
        scope: u64,
        checked: bool,
    ) -> Self {
        let premise = Arc::new(ObjectTypePremise {
            parameter,
            class: class.clone(),
            scope,
        });
        Self {
            class,
            checked,
            premise_fingerprint: origin_fingerprint(scope, parameter),
            premises: imbl::OrdMap::unit((scope, parameter), premise),
        }
    }

    pub(super) fn has_class(&self, class: &effective_type::CAccessClass) -> bool {
        self.checked && &self.class == class
    }

    /// Recognizing an unchanged pointer view must not walk its premises.
    pub(super) fn same_source(&self, other: &Self) -> bool {
        self.class == other.class
            && self.checked == other.checked
            && self.premise_fingerprint == other.premise_fingerprint
            && self.premises.ptr_eq(&other.premises)
    }

    pub(super) fn merge(mut self, other: &Self) -> Self {
        debug_assert_eq!(self.class, other.class);
        self.checked &= other.checked;
        if self.premises.ptr_eq(&other.premises) {
            return self;
        }
        for (index, premise) in &other.premises {
            crate::instrumentation::record_deterministic_work(1);
            if !self.premises.contains_key(index) {
                self.premise_fingerprint ^= origin_fingerprint(index.0, index.1);
                self.premises.insert(*index, premise.clone());
            }
        }
        self
    }
}

impl From<effective_type::CAccessClass> for ObjectTypeEvidence {
    fn from(class: effective_type::CAccessClass) -> Self {
        Self {
            class,
            checked: true,
            premise_fingerprint: 0,
            premises: Default::default(),
        }
    }
}

impl PartialEq for ObjectTypeEvidence {
    fn eq(&self, other: &Self) -> bool {
        self.class == other.class
            && self.checked == other.checked
            && self.premise_fingerprint == other.premise_fingerprint
            && self.premises == other.premises
    }
}
impl Eq for ObjectTypeEvidence {}
impl PartialOrd for ObjectTypeEvidence {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for ObjectTypeEvidence {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.class
            .cmp(&other.class)
            .then_with(|| self.checked.cmp(&other.checked))
            .then_with(|| self.premise_fingerprint.cmp(&other.premise_fingerprint))
            .then_with(|| {
                if self.premises.ptr_eq(&other.premises) {
                    std::cmp::Ordering::Equal
                } else {
                    self.premises.cmp(&other.premises)
                }
            })
    }
}
impl std::hash::Hash for ObjectTypeEvidence {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.class.hash(state);
        self.checked.hash(state);
        self.premise_fingerprint.hash(state);
    }
}

/// Native function proofs retain their producer's outcomes. Reading them
/// does not parse or re-check the theorem that the same producer emitted.
pub(in crate::kernel) fn published_execution_pointer_result<'a>(
    executions: impl IntoIterator<Item = &'a super::CheckedFunctionExecution>,
) -> Option<Arc<PurePointerResult>> {
    pointer_result_from_outcomes(
        executions
            .into_iter()
            .flat_map(|execution| execution.published_outcomes.iter())
            .map(|publication| Some(publication.specification().outcome())),
    )
}

fn pointer_result_from_outcomes<'a>(
    outcomes: impl IntoIterator<Item = Option<&'a FunctionOutcome>>,
) -> Option<Arc<PurePointerResult>> {
    let mut result = PurePointerResult {
        classes: BTreeSet::new(),
        arguments: BTreeSet::new(),
    };
    for outcome in outcomes {
        let FunctionOutcome::Return { value, state } = outcome? else {
            continue;
        };
        let Some(pointer) = value.pointer() else {
            continue;
        };
        if pointer.is_null() {
            continue;
        }
        let evidence = pointer.object_origin_evidence().cloned().or_else(|| {
            matches!(pointer.offset.view(), OffsetView::Constant(0))
                .then(|| {
                    state
                        .memory()
                        .declared_class(pointer.address())
                        .map(ObjectTypeEvidence::from)
                })
                .flatten()
        })?;
        if evidence.premises.is_empty() {
            if !evidence.checked {
                return None;
            }
            result.classes.insert(evidence.class.clone());
        } else {
            result
                .arguments
                .extend(evidence.premises.values().map(|premise| premise.parameter));
        }
    }
    Some(Arc::new(result))
}

pub(super) fn check_requirements(
    name: &str,
    parameters: &[ProgramParameter],
    requirements: &ObjectTypeRequirements,
    values: &mut [ProgramValue],
    memory: &SymbolicMemory,
    assumptions: &PureFactContext,
) -> Option<RuntimeError> {
    check_requirement_slice(name, parameters, requirements, values, 0, |value, class| {
        refine_object_pointer_argument(value, class, memory, assumptions)
    })
}

pub(super) fn check_value_requirements(
    name: &str,
    interface: &FunctionContractInterface,
    values: &mut [crate::kernel::StoredProgramValue],
    memory: &SymbolicMemory,
    assumptions: &PureFactContext,
) -> Option<RuntimeError> {
    check_requirement_slice(
        name,
        interface.value_parameters(),
        interface.object_type_requirements(),
        values,
        interface.parameters().len(),
        |value, class| {
            let Some(pointer) = value.value().pointer() else {
                return false;
            };
            let mut refined = ProgramValue::Pointer(pointer.clone());
            if !refine_object_pointer_argument(&mut refined, class, memory, assumptions) {
                return false;
            }
            if !matches!(&refined, ProgramValue::Pointer(result) if result == pointer) {
                *value = refined.into();
            }
            true
        },
    )
}

fn check_requirement_slice<V>(
    name: &str,
    parameters: &[ProgramParameter],
    requirements: &ObjectTypeRequirements,
    values: &mut [V],
    offset: usize,
    mut refine: impl FnMut(&mut V, &crate::kernel::effective_type::CAccessClass) -> bool,
) -> Option<RuntimeError> {
    requirements
        .range(offset..offset + parameters.len())
        .find_map(|(index, class)| {
            crate::instrumentation::record_deterministic_work(1);
            let local = index - offset;
            let Some(value) = values.get_mut(local) else {
                return Some(RuntimeError::FunctionContract(format!(
                    "call to `{name}` lacks value for typed parameter `{}`",
                    parameters[local].name()
                )));
            };
            (!refine(value, class)).then(|| {
            RuntimeError::FunctionContract(format!(
                "call to `{name}` parameter `{}` requires original object class `{class}` or null",
                parameters[local].name()
            ))
        })
        })
}

mod contract_requirements;
pub(super) use contract_requirements::{
    declared_requirements, declared_return_class, direct_result, result_nonnull,
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::effective_type::{CAccessClass, CStructClass};
    fn class() -> CAccessClass {
        CAccessClass::Struct(CStructClass::opaque("node"))
    }

    #[test]
    fn common_pointer_evidence_requires_every_nonnull_source() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = ProgramType::Int32.ptr();
        let parameter = |i, checked| {
            Pointer::new(Address::symbolic(Variable(i as u64)), ty).with_object_type_evidence(Some(
                ObjectTypeEvidence::parameter(class(), i, 7, checked),
            ))
        };
        let left = parameter(0, true);
        let right = parameter(1, true);
        let null = Pointer::new(Address::null(), ty);
        let common = |p: &Pointer, q: &Pointer| {
            ObjectTypeEvidence::common_origin(None, [Some(p.shared()), Some(q.shared())])
        };
        assert_eq!(common(&null, &null), (true, None));
        assert_eq!(
            common(&null, &left),
            (false, left.object_origin_evidence().cloned())
        );
        let (all_null, evidence) = common(&left, &right);
        assert!(!all_null);
        let evidence = evidence.unwrap();
        assert!(evidence.has_class(&class()));
        assert_eq!(evidence.premises.len(), 2);
        let (_, unchecked) = common(&left, &parameter(1, false));
        assert!(!unchecked.unwrap().has_class(&class()));
        let unknown = Pointer::new(Address::symbolic(Variable(3)), ty);
        assert_eq!(common(&left, &unknown), (false, None));
    }

    #[test]
    fn declared_provenance_supply_type_evidence_without_changing_pointer_views() {
        let object = Address::new("declared_node".into(), AddressOffset::constant(0));
        let memory =
            SymbolicMemory::new().with_classed_block(object.base.clone(), Some(class()), 8);
        let make = |provenance| {
            let ProgramValue::Pointer(pointer) = ProgramValue::typed_pointer(
                Address::symbolic(Variable(900_010)),
                ProgramType::Int32.ptr(),
            ) else {
                unreachable!()
            };
            ProgramValue::Pointer(pointer.with_provenance(provenance))
        };
        let original = make(object.clone());
        let mut refined = original.clone();
        assert!(refine_object_pointer_argument(
            &mut refined,
            &class(),
            &memory,
            &PureFactContext::new(),
        ));
        let (ProgramValue::Pointer(before), ProgramValue::Pointer(after)) = (&original, &refined)
        else {
            unreachable!()
        };
        assert!(after.supports_object_class(&class()));
        assert_eq!(after.address(), before.address());
        assert_eq!(after.provenance(), before.provenance());
        assert_eq!(after.bounds(), before.bounds());
        assert_eq!(after.bounds_are_known(), before.bounds_are_known());
        assert_eq!(after.bounds_owner(), before.bounds_owner());

        let other = CAccessClass::Struct(CStructClass::opaque("other"));
        for (mut value, declared) in [
            (original.clone(), SymbolicMemory::new()),
            (
                make(object.with_offset(AddressOffset::constant(4))),
                memory.clone(),
            ),
            (
                original.with_pointer_object_class(Some(other)),
                memory.clone(),
            ),
        ] {
            assert!(!refine_object_pointer_argument(
                &mut value,
                &class(),
                &declared,
                &PureFactContext::new(),
            ));
        }
    }

    #[test]
    fn unrequired_formal_origins_survive_pointer_words_without_becoming_type_evidence() {
        let value = ProgramValue::typed_pointer(
            Address::symbolic(Variable(900_001)),
            ProgramType::Int32.ptr(),
        )
        .with_contract_pointer_object_class(Some(class()), None, 0, 42);
        let ProgramValue::Pointer(pointer) = value else {
            unreachable!()
        };
        assert!(!pointer.supports_object_class(&class()));
        let context = PureFactContext::new();
        let word = super::super::eval::cast_program_value_to_type(
            ProgramValue::Pointer(pointer.clone()),
            ProgramType::UInt64,
            super::super::eval::IntegerConversion::Modular,
            &mut Vec::new(),
            &context,
        )
        .unwrap();
        assert!(matches!(word, ProgramValue::PointerInteger(_)));
        let decoded = super::super::eval::cast_program_value_to_type(
            word,
            ProgramType::Int32.ptr(),
            super::super::eval::IntegerConversion::Modular,
            &mut Vec::new(),
            &context,
        )
        .unwrap();
        let ProgramValue::Pointer(decoded) = decoded else {
            unreachable!()
        };
        assert!(!decoded.supports_object_class(&class()));
        assert_eq!(
            decoded.object_origin_evidence(),
            pointer.object_origin_evidence()
        );
    }
    #[test]
    fn numeric_address_annotations_cannot_manufacture_nominal_type_evidence() {
        let _session = crate::kernel::VerificationSession::enter();
        let original = ProgramValue::typed_pointer(
            Address::symbolic(Variable(900_002)),
            ProgramType::Int32.ptr(),
        )
        .with_pointer_object_class(Some(class()));
        let ProgramValue::Pointer(source) = &original else {
            unreachable!()
        };
        let bits = crate::kernel::KernelTerm::rewritten_integer_address(
            crate::kernel::MachineIntegerType::UInt64,
            source.address(),
            source.object_class(),
        );
        let decoded = super::super::eval::pointer_tags::cast_tagged_address_to_pointer_view(
            crate::kernel::MachineOperandView::Shared(&bits),
            &PureFactContext::new(),
            &mut Vec::new(),
            ProgramType::Int32.ptr(),
        )
        .unwrap()
        .unwrap();
        assert_eq!(decoded.object_class(), Some(class()));
        assert!(!decoded.supports_object_class(&class()));
        let mut decoded = ProgramValue::Pointer(decoded);
        let facts = PureFactContext::new().assume_proposition(Proposition::Predicate {
            name: "checked_source".into(),
            arguments: vec![Term::ProgramValue((original.clone()).into())],
        });
        assert!(refine_object_pointer_argument(
            &mut decoded,
            &class(),
            &SymbolicMemory::new(),
            &facts
        ));
        let word = super::super::eval::cast_program_value_to_type(
            original,
            ProgramType::UInt64,
            super::super::eval::IntegerConversion::Modular,
            &mut Vec::new(),
            &PureFactContext::new(),
        )
        .unwrap();
        let decoded = super::super::eval::cast_program_value_to_type(
            word,
            ProgramType::Int32.ptr(),
            super::super::eval::IntegerConversion::Modular,
            &mut Vec::new(),
            &PureFactContext::new(),
        )
        .unwrap();
        assert!(
            matches!(decoded, ProgramValue::Pointer(pointer) if pointer.supports_object_class(&class()))
        );
    }

    #[test]
    fn returned_alternatives_combine_origins_without_demanding_equal_origin_ids() {
        let values: Vec<_> = (0..2)
            .map(|index| {
                PureFunctionArgument::from(
                    ProgramValue::typed_pointer(
                        Address::symbolic(Variable(900_002 + index as u64)),
                        ProgramType::Int32.ptr(),
                    )
                    .with_contract_pointer_object_class(
                        Some(class()),
                        Some(class()),
                        index,
                        43,
                    ),
                )
            })
            .collect();
        let summary = PurePointerResult {
            classes: Default::default(),
            arguments: BTreeSet::from([0, 1]),
        };
        let (_, evidence) = pure_pointer_result_class(Some(&summary), |index| values.get(index));
        let evidence = evidence.unwrap();
        assert!(evidence.has_class(&class()));
        assert_eq!(evidence.premises.len(), 2);
    }

    #[test]
    fn pointer_result_uses_only_selected_native_and_descriptor_positions() {
        let pointer = |index: usize, origin: CAccessClass| {
            ProgramValue::typed_pointer(
                Address::symbolic(Variable(900_020 + index as u64)),
                ProgramType::Int32.ptr(),
            )
            .with_contract_pointer_object_class(
                Some(origin.clone()),
                Some(origin),
                index,
                44,
            )
        };
        let native = [
            crate::kernel::test_terms::int32_literal_value(7),
            pointer(1, class()),
            ProgramValue::typed_pointer(Address::null(), ProgramType::Int32.ptr()),
            pointer(3, class()),
            pointer(4, CAccessClass::Struct(CStructClass::opaque("other"))),
        ];
        let mut descriptors = native.clone().map(PureFunctionArgument::from);
        descriptors[1] = PureFunctionArgument::ArrayRef {
            point: None,
            pointer: native[1].clone(),
            element_type: ProgramType::Int32,
        };
        let check = |positions: &[usize], all_null: bool, premises: Option<usize>| {
            let summary = PurePointerResult {
                classes: Default::default(),
                arguments: positions.iter().copied().collect(),
            };
            for (null, evidence) in [
                pure_pointer_result_class_from(Some(&summary), |index| {
                    assert!(positions.contains(&index));
                    native.get(index)
                }),
                pure_pointer_result_class(Some(&summary), |index| {
                    assert!(positions.contains(&index));
                    descriptors.get(index)
                }),
            ] {
                assert_eq!(null, all_null);
                assert_eq!(
                    evidence.map(|e| {
                        assert!(e.has_class(&class()));
                        e.premises.len()
                    }),
                    premises
                );
            }
        };
        check(&[1, 2, 3], false, Some(2));
        check(&[2], true, None);
        check(&[1, 4], false, None);
        check(&[0, 1], false, None);
        check(&[1, 5], false, None);
    }

    mod scaling_tests {
        include!("../scaling_tests/kernel/object_types/tests.rs");
    }
}
