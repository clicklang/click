//! Immutable evaluated sequence elements. Native inputs and selected native
//! readings stay explicit; produced values retain their existing common roots.
use super::*;
use crate::kernel::{ExecutionValue, RetainedProgramValue};

#[derive(Clone)]
pub struct SequenceValues(Arc<SequenceValuesStorage>);
enum SequenceValuesStorage {
    Input(Arc<[ProgramValue]>),
    Retained(Box<[RetainedProgramValue]>),
}
impl SequenceValues {
    pub fn len(&self) -> usize {
        match self.0.as_ref() {
            SequenceValuesStorage::Input(values) => values.len(),
            SequenceValuesStorage::Retained(values) => values.len(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// The selected native compatibility reading, without exporting other elements.
    pub fn get(&self, index: usize) -> Option<&ProgramValue> {
        match self.0.as_ref() {
            SequenceValuesStorage::Input(values) => values.get(index),
            SequenceValuesStorage::Retained(values) => {
                values.get(index).map(RetainedProgramValue::old_form)
            }
        }
    }
    pub fn iter(&self) -> SequenceValuesIter<'_> {
        SequenceValuesIter {
            values: self,
            range: 0..self.len(),
        }
    }
    #[cfg(test)]
    pub(crate) fn retained_value(&self, index: usize) -> Option<ExecutionValue> {
        match self.0.as_ref() {
            SequenceValuesStorage::Input(values) => {
                values.get(index).cloned().map(ExecutionValue::Native)
            }
            SequenceValuesStorage::Retained(values) => values
                .get(index)
                .cloned()
                .map(RetainedProgramValue::into_value),
        }
    }
    pub fn retained_element(&self, index: usize) -> Option<&RetainedProgramValue> {
        match self.0.as_ref() {
            SequenceValuesStorage::Input(_) => None,
            SequenceValuesStorage::Retained(values) => values.get(index),
        }
    }
    pub(crate) fn retained_value_ref(&self, index: usize) -> Option<&ExecutionValue> {
        self.retained_element(index)
            .map(RetainedProgramValue::value)
    }
    pub(in crate::kernel) fn float_operand(&self, index: usize) -> Option<FloatOperandView<'_>> {
        match self.0.as_ref() {
            SequenceValuesStorage::Input(values) => {
                FloatOperandView::from_value(values.get(index)?)
            }
            SequenceValuesStorage::Retained(values) => values.get(index)?.value().float(),
        }
    }
    pub(in crate::kernel) fn machine_operand(
        &self,
        index: usize,
    ) -> Option<(MachineIntegerType, MachineOperandView<'_>)> {
        match self.0.as_ref() {
            SequenceValuesStorage::Retained(values) => {
                let item = values.get(index)?;
                if item.is_pointer_integer() {
                    return None;
                }
                item.value().written_machine()
            }
            SequenceValuesStorage::Input(values) => values.get(index)?.written_integer_operand(),
        }
    }
    /// The scalar comparison of an admitted integer may project the numeric
    /// component of a pointer-sized word in the opposite slot.
    pub(in crate::kernel) fn pointer_integer_numeric(
        &self,
        index: usize,
    ) -> Option<RetainedProgramValue> {
        match self.0.as_ref() {
            SequenceValuesStorage::Input(values) => {
                let value @ ProgramValue::PointerInteger(_) = values.get(index)? else {
                    return None;
                };
                Some(value.numeric_value().clone().into())
            }
            SequenceValuesStorage::Retained(values) => {
                let value = values.get(index)?;
                (value.is_pointer_integer()
                    || matches!(
                        value.root().and_then(KernelTerm::written_argument),
                        Some(crate::kernel::program_argument!(
                            ProgramValue::PointerInteger(_)
                        ))
                    ))
                .then(|| value.numeric_value())
            }
        }
    }
    pub(crate) fn map_values(
        &self,
        mut native: impl FnMut(&ProgramValue) -> ProgramValue,
        mut retained: impl FnMut(&ExecutionValue) -> ExecutionValue,
    ) -> Self {
        match self.0.as_ref() {
            SequenceValuesStorage::Input(values) => {
                Self::from(values.iter().map(&mut native).collect::<Vec<_>>())
            }
            SequenceValuesStorage::Retained(values) => {
                Self::from_values(values.iter().map(|value| retained(value.value())))
            }
        }
    }
    pub fn from_values(values: impl IntoIterator<Item = ExecutionValue>) -> Self {
        Self(Arc::new(SequenceValuesStorage::Retained(
            values.into_iter().map(RetainedProgramValue::from).collect(),
        )))
    }
}
impl From<Arc<[ProgramValue]>> for SequenceValues {
    fn from(values: Arc<[ProgramValue]>) -> Self {
        Self(Arc::new(SequenceValuesStorage::Input(values)))
    }
}
impl From<Vec<ProgramValue>> for SequenceValues {
    fn from(values: Vec<ProgramValue>) -> Self {
        Self::from(Arc::<[ProgramValue]>::from(values))
    }
}
impl<const N: usize> From<[ProgramValue; N]> for SequenceValues {
    fn from(values: [ProgramValue; N]) -> Self {
        Self::from(Vec::from(values))
    }
}
impl FromIterator<ProgramValue> for SequenceValues {
    fn from_iter<I: IntoIterator<Item = ProgramValue>>(values: I) -> Self {
        Self::from(values.into_iter().collect::<Vec<_>>())
    }
}
impl PartialEq for SequenceValues {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || self.iter().eq(other.iter())
    }
}
impl Eq for SequenceValues {}
impl PartialOrd for SequenceValues {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for SequenceValues {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.iter().cmp(other.iter())
    }
}
impl Hash for SequenceValues {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.len().hash(state);
        for value in self.iter() {
            value.hash(state);
        }
    }
}
impl std::fmt::Debug for SequenceValues {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_list().entries(self.iter()).finish()
    }
}
pub struct SequenceValuesIter<'a> {
    values: &'a SequenceValues,
    range: std::ops::Range<usize>,
}
impl<'a> Iterator for SequenceValuesIter<'a> {
    type Item = &'a ProgramValue;
    fn next(&mut self) -> Option<Self::Item> {
        self.range.next().and_then(|index| self.values.get(index))
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.range.size_hint()
    }
}
impl DoubleEndedIterator for SequenceValuesIter<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.range
            .next_back()
            .and_then(|index| self.values.get(index))
    }
}
impl ExactSizeIterator for SequenceValuesIter<'_> {}
impl std::iter::FusedIterator for SequenceValuesIter<'_> {}
impl<'a> IntoIterator for &'a SequenceValues {
    type Item = &'a ProgramValue;
    type IntoIter = SequenceValuesIter<'a>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// A sequence is a logical value. Array references keep their read point
/// and pointer in the application, while a sequence keeps its own elements.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct SequenceTerm {
    ty: SequenceType,
    node: Arc<SequenceTermNode>,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum SequenceTermNode {
    Literal(SequenceValues),
    Concat(SequenceTerm, SequenceTerm),
}

impl SequenceTerm {
    pub fn ty(&self) -> SequenceType {
        self.ty
    }

    pub fn element_type(&self) -> Option<ProgramType> {
        self.ty.element()
    }

    pub fn node(&self) -> &Arc<SequenceTermNode> {
        &self.node
    }

    /// Select the literal's domain as each producer enters storage. No
    /// export or second traversal of the stored elements is needed.
    pub fn literal(values: impl IntoIterator<Item = ExecutionValue>) -> Option<Self> {
        let mut ty = SequenceType::EMPTY;
        let elements = values
            .into_iter()
            .map(|value| {
                crate::instrumentation::record_deterministic_work(1);
                ty = ty.common(SequenceType::of(value.program_type())?)?;
                Some(RetainedProgramValue::from(value))
            })
            .collect::<Option<Box<[_]>>>()?;
        let values = SequenceValues(Arc::new(SequenceValuesStorage::Retained(elements)));
        Some(Self {
            ty,
            node: Arc::new(SequenceTermNode::Literal(values)),
        })
    }

    /// Match element types before reducing a neutral empty concatenand.
    /// A retained expression preserves both written children.
    pub(in crate::kernel) fn concatenate(left: Self, right: Self, retain: bool) -> Option<Self> {
        crate::instrumentation::record_deterministic_work(1);
        let ty = left.ty.common(right.ty)?;
        if !retain {
            if right.ty == ty
                && matches!(left.node.as_ref(), SequenceTermNode::Literal(values) if values.is_empty())
            {
                return Some(right);
            }
            if left.ty == ty
                && matches!(right.node.as_ref(), SequenceTermNode::Literal(values) if values.is_empty())
            {
                return Some(left);
            }
        }
        Some(Self {
            ty,
            node: Arc::new(SequenceTermNode::Concat(left, right)),
        })
    }

    pub(in crate::kernel) fn empty_at(ty: SequenceType) -> Self {
        Self {
            ty,
            node: Arc::new(SequenceTermNode::Literal(Vec::<ProgramValue>::new().into())),
        }
    }

    /// Concatenation children can be the same immutable suffix. A sequence
    /// introduces no binders, so each node has one substitution environment
    /// during this operation. Pointer identity is local to this walk.
    fn map_literals(
        &self,
        mut map: impl FnMut(SequenceType, &SequenceValues) -> Option<SequenceValues>,
    ) -> Option<Self> {
        let mut done = std::collections::HashMap::<_, Self>::new();
        let mut pending = vec![(self, false)];
        while let Some((term, ready)) = pending.pop() {
            let id = Arc::as_ptr(&term.node);
            if done.contains_key(&id) {
                continue;
            }
            let node = match term.node.as_ref() {
                SequenceTermNode::Literal(values) => {
                    SequenceTermNode::Literal(map(term.ty, values)?)
                }
                SequenceTermNode::Concat(left, right) if !ready => {
                    pending.push((term, true));
                    pending.push((right, false));
                    pending.push((left, false));
                    continue;
                }
                SequenceTermNode::Concat(left, right) => SequenceTermNode::Concat(
                    done[&Arc::as_ptr(&left.node)].clone(),
                    done[&Arc::as_ptr(&right.node)].clone(),
                ),
            };
            crate::instrumentation::record_deterministic_work(1);
            done.insert(
                id,
                Self {
                    ty: term.ty,
                    node: Arc::new(node),
                },
            );
        }
        done.remove(&Arc::as_ptr(&self.node))
    }

    pub(in crate::kernel) fn map_values(
        &self,
        mut native: impl FnMut(&ProgramValue) -> ProgramValue,
        mut retained: impl FnMut(&ExecutionValue) -> ExecutionValue,
    ) -> Self {
        self.map_literals(|ty, values| {
            crate::instrumentation::record_deterministic_work(values.len());
            Some(values.map_values(
                |value| {
                    let replacement = native(value);
                    assert_eq!(
                        ty.element(),
                        Some(replacement.program_type()),
                        "type-preserving sequence substitution"
                    );
                    replacement
                },
                |value| {
                    let replacement = retained(value);
                    assert_eq!(
                        ty.element(),
                        Some(replacement.program_type()),
                        "type-preserving sequence substitution"
                    );
                    replacement
                },
            ))
        })
        .expect("total sequence substitution")
    }

    pub(crate) fn map_program_values(
        &self,
        mut map: impl FnMut(&ExecutionValue) -> ExecutionValue,
    ) -> Option<Self> {
        self.map_literals(|ty, values| {
            let elements = (0..values.len())
                .map(|index| {
                    crate::instrumentation::record_deterministic_work(1);
                    let value = match values.retained_value_ref(index) {
                        Some(value) => map(value),
                        None => map(&ExecutionValue::Native(
                            values.get(index).expect("sequence element").clone(),
                        )),
                    };
                    (ty.element() == Some(value.program_type()))
                        .then(|| RetainedProgramValue::from(value))
                })
                .collect::<Option<Box<[_]>>>()?;
            Some(SequenceValues(Arc::new(SequenceValuesStorage::Retained(
                elements,
            ))))
        })
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn fixture(element: Option<ProgramType>, node: SequenceTermNode) -> Self {
        let ty = element.map_or(SequenceType::EMPTY, |ty| {
            SequenceType::of(ty).expect("sequence element")
        });
        Self {
            ty,
            node: Arc::new(node),
        }
    }
}
