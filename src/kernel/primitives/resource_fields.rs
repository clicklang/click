//! Immutable resource fields. Producers keep their common roots;
//! native input lists and selected compatibility readers stay explicit.
use super::integer::IntegerShallowKey;
use super::*;
use crate::kernel::execution_value::storage_keys::{
    AlgebraicStorageKey, ProgramStorageKey, algebraic_for_root,
};
use crate::kernel::{ExecutionValue, RetainedProgramValue};
use std::borrow::Cow;

/// Borrowed native field output without allocating a second enclosing value.
/// Variant order follows `AlgebraicValue` for its existing identity contract.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum ResourceFieldValue<'a> {
    Program(&'a ProgramValue),
    Integer(&'a IntegerTerm),
    Algebraic(&'a AlgebraicTerm),
}
impl<'a> From<&'a AlgebraicValue> for ResourceFieldValue<'a> {
    fn from(value: &'a AlgebraicValue) -> Self {
        match value {
            AlgebraicValue::Program(value) => Self::Program(value),
            AlgebraicValue::Integer(value) => Self::Integer(value),
            AlgebraicValue::Algebraic(value) => Self::Algebraic(value),
        }
    }
}
impl<'a> ResourceFieldValue<'a> {
    pub fn as_program_value(self) -> Option<&'a ProgramValue> {
        match self {
            Self::Program(value) => Some(value),
            _ => None,
        }
    }
    /// A field of a source type parameter carries its algebraic term inside
    /// the program value. Origin tracking and raising use the same term.
    pub fn as_algebraic_term(self) -> Option<&'a AlgebraicTerm> {
        match self {
            Self::Algebraic(term) => Some(term),
            Self::Program(ProgramValue::Parameter(term)) => Some(term),
            _ => None,
        }
    }
    pub fn into_native(self) -> AlgebraicValue {
        match self {
            Self::Program(value) => AlgebraicValue::Program(value.clone()),
            Self::Integer(value) => AlgebraicValue::Integer(value.clone()),
            Self::Algebraic(value) => AlgebraicValue::Algebraic(value.clone()),
        }
    }
}

#[derive(Eq, PartialEq, Hash, Ord, PartialOrd)]
enum FieldKey {
    Program(ProgramStorageKey),
    Integer(IntegerShallowKey),
    Algebraic(AlgebraicStorageKey),
}

impl FieldKey {
    fn native(value: &AlgebraicValue) -> Self {
        match value {
            AlgebraicValue::Program(value) => Self::Program(ProgramStorageKey::native(value)),
            AlgebraicValue::Integer(value) => Self::Integer(value.shallow_key()),
            AlgebraicValue::Algebraic(value) => Self::Algebraic(AlgebraicStorageKey::native(value)),
        }
    }
}

#[derive(Clone, Debug)]
pub enum StoredResourceField {
    Input(AlgebraicValue),
    Program(RetainedProgramValue),
    Integer(KernelTerm),
    Algebraic(KernelTerm),
}
impl StoredResourceField {
    /// A captured Integer kept as a native field input, so its field key and
    /// identity stay the native ones until shared inputs carry their own.
    // TODO (B): store the shared root once native-keyed inputs are gone.
    pub fn integer_input(value: &SharedIntegerTerm) -> Self {
        Self::Input(AlgebraicValue::Integer(value.as_ref().clone()))
    }
    pub fn from_minted(value: AlgebraicValue) -> Self {
        match value {
            AlgebraicValue::Program(value) => {
                let root = KernelTermImport::default().program_value(&value);
                Self::from_program(ExecutionValue::Shared(root))
            }
            AlgebraicValue::Integer(value) => {
                Self::Integer(KernelTermImport::for_exact_field_inputs().integer(&value.into()))
            }
            AlgebraicValue::Algebraic(value) => {
                Self::Algebraic(KernelTermImport::for_exact_field_inputs().algebraic(&value))
            }
        }
    }
    pub fn from_program(value: ExecutionValue) -> Self {
        match StoredExecutionValue::from(value).into_value() {
            ExecutionValue::Native(value) => Self::Input(AlgebraicValue::Program(value)),
            value => Self::Program(value.into()),
        }
    }
    fn key(&self) -> FieldKey {
        match self {
            Self::Input(value) => FieldKey::native(value),
            Self::Program(value) => FieldKey::Program(value.storage_key().clone()),
            Self::Integer(root) => {
                FieldKey::Integer(root.integer_exact_key().expect("Integer field"))
            }
            Self::Algebraic(root) => FieldKey::Algebraic(algebraic_for_root(root)),
        }
    }

    fn native(&self) -> ResourceFieldValue<'_> {
        self.root().native()
    }

    fn root(&self) -> ResourceFieldRoot<'_> {
        match self {
            Self::Input(value) => ResourceFieldRoot::Input(value.into()),
            Self::Program(value) => ResourceFieldRoot::Program(value),
            Self::Integer(root) => ResourceFieldRoot::Integer(root),
            Self::Algebraic(root) => ResourceFieldRoot::Algebraic(root),
        }
    }
}

/// One field as it is stored: a native input as written, or the root its
/// producer retained. Reading it builds no native form.
#[derive(Clone, Copy, Debug)]
pub enum ResourceFieldRoot<'a> {
    Input(ResourceFieldValue<'a>),
    Program(&'a RetainedProgramValue),
    Integer(&'a KernelTerm),
    Algebraic(&'a KernelTerm),
}

impl<'a> ResourceFieldRoot<'a> {
    /// Native algebraic inputs need their complete admission check.
    /// Retained roots have already been checked, but their storage tag
    /// must agree with the root even for a forged public input.
    fn matches_type(self, expected: &KernelType) -> bool {
        match self {
            Self::Input(ResourceFieldValue::Integer(_)) => *expected == KernelType::Integer,
            Self::Input(ResourceFieldValue::Program(value)) => {
                *expected == KernelType::Program(value.program_type())
            }
            Self::Input(ResourceFieldValue::Algebraic(value)) => {
                matches!(expected, KernelType::Algebraic(ty) if *ty == value.algebraic_type)
                    && value.is_well_formed()
            }
            Self::Program(value) => *expected == KernelType::Program(value.program_type()),
            Self::Integer(root) => *expected == KernelType::Integer && root.ty() == expected,
            Self::Algebraic(root) => {
                matches!(expected, KernelType::Algebraic(_)) && root.ty() == expected
            }
        }
    }

    /// The native view of this field, for a reader not yet moved to roots:
    /// a retained field builds its native form.
    pub(crate) fn native(self) -> ResourceFieldValue<'a> {
        match self {
            Self::Input(value) => value,
            Self::Program(value) => ResourceFieldValue::Program(value.old_form()),
            Self::Integer(root) => {
                ResourceFieldValue::Integer(root.integer_native_compat().expect("Integer field"))
            }
            Self::Algebraic(root) => ResourceFieldValue::Algebraic(
                root.algebraic_native_term().expect("algebraic field"),
            ),
        }
    }
}

/// A retained program value's pointer without its compatibility export
/// when the handle is already its own written pointer.
fn retained_pointer(value: &RetainedProgramValue) -> Option<&Pointer> {
    let root = match value.value() {
        ExecutionValue::Native(ProgramValue::Pointer(pointer)) => return Some(pointer),
        ExecutionValue::Native(_) => return None,
        ExecutionValue::Shared(root) => root,
    };
    let payload = root.pointer_payload();
    if let Some(pointer) = payload.and_then(crate::kernel::SharedPointer::written_view) {
        return Some(pointer);
    }
    // Transitional: a handle whose export rebuilds it, or refuses, is read
    // through its compatibility export. No mdtest reaches this (the pointer
    // field census found 0 such fields among 57,183 field walks); it goes
    // when the export does.
    let ty = value.program_type();
    if payload.is_none() && !ty.is_pointer() {
        return None;
    }
    match value.old_form() {
        ProgramValue::Pointer(pointer) => Some(pointer),
        _ => None,
    }
}

/// The fields of a resource. As the arguments of a held composite they also
/// say which instance the fact is ([`InstanceMark`]), which is no part of
/// their equality, hashing or order.
#[derive(Clone)]
pub struct ResourceFieldValues(Arc<FieldData>, InstanceMark);

/// Which instance of a composite a held fact is. Two instances can have equal
/// arguments and hide different pointers, so the pointers one hides are named
/// by its identity. The mark travels with every copy of the fact.
///
/// A fact lowered from a clause has no identity: it says what is asked for,
/// and the resource context gives one to each fact it takes in.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct InstanceMark {
    pub(in crate::kernel) identity: Option<HeldInstance>,
    /// The definition hides a pointer, so equal instances never merge.
    pub(in crate::kernel) hides_pointer: bool,
}

/// The identity of one held instance, unique in the session.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct HeldInstance(std::num::NonZeroU64);

/// The instances [`HeldInstance::inside`] gave, by where they are, and the
/// other way round.
#[derive(Default)]
struct InstancePlaces {
    outer: std::collections::HashMap<HeldInstance, (HeldInstance, usize)>,
    inner: std::collections::HashMap<HeldInstance, Vec<HeldInstance>>,
}
static PLACES: std::sync::LazyLock<std::sync::Mutex<InstancePlaces>> =
    std::sync::LazyLock::new(std::sync::Mutex::default);

impl HeldInstance {
    pub(in crate::kernel) fn fresh() -> Self {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        let next = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Self(std::num::NonZeroU64::new(next).expect("instance identities exhausted"))
    }

    /// The instance at clause `index` of this one's body. It is a hash, like
    /// the names it goes into, with the top bit set, which no counted identity
    /// reaches.
    pub(in crate::kernel) fn inside(self, index: usize) -> Self {
        use std::hash::{Hash, Hasher};
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        (self, index).hash(&mut hasher);
        let inner = Self(
            std::num::NonZeroU64::new(hasher.finish() | (1 << 63)).expect("the top bit is set"),
        );
        let mut places = PLACES.lock().expect("instance places");
        if places.outer.insert(inner, (self, index)).is_none() {
            places.inner.entry(self).or_default().push(inner);
        }
        inner
    }

    /// Those [`Self::inside`] gave for this one.
    pub(in crate::kernel) fn inner(self) -> Vec<Self> {
        let places = PLACES.lock().expect("instance places");
        places.inner.get(&self).cloned().unwrap_or_default()
    }

    /// The instance whose body [`Self::inside`] gave this one, and the clause.
    pub(in crate::kernel) fn place(self) -> Option<(Self, usize)> {
        (self.0.get() >> 63 == 1).then(|| {
            PLACES
                .lock()
                .expect("instance places")
                .outer
                .get(&self)
                .copied()
                .expect("an inner instance has a place")
        })
    }
}
struct FieldData {
    values: FieldStorage,
    keys: std::sync::OnceLock<Box<[FieldKey]>>,
    moment: Option<ResourceMoment>,
}
/// The memory state a named resource is described in. A `contains` or
/// `separate` fact about a resource whose footprint is read from memory names
/// one, so the fact does not outlive a change in what the resource covers.
/// Held ownership has none: it is always of the current state.
#[derive(Clone)]
pub struct ResourceMoment {
    pub(in crate::kernel) memory: SharedMemory,
    /// Where `memory` is the state; not part of the identity, as in
    /// `Proposition::ResourceViewable`.
    pub(in crate::kernel) point: super::program_point::PathLink,
    /// Whether the resource owns every cell its footprint is read from. Fixed
    /// by its definition, and part of the identity, so a description made
    /// for the other kind of definition names nothing.
    pub(in crate::kernel) while_held: bool,
}
impl std::fmt::Debug for ResourceMoment {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("ResourceMoment")
    }
}
impl PartialEq for ResourceMoment {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}
impl Eq for ResourceMoment {}
impl Ord for ResourceMoment {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key().cmp(&other.key())
    }
}
impl PartialOrd for ResourceMoment {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Hash for ResourceMoment {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}
impl ResourceMoment {
    fn key(&self) -> (&SharedMemory, bool) {
        (&self.memory, self.while_held)
    }
    pub fn is_of(&self, state: &ExecutionState) -> bool {
        self.memory == *state.description().current_memory()
    }
    pub fn memory(&self) -> &SymbolicMemory {
        self.memory.memory()
    }
    pub fn shared_memory(&self) -> &SharedMemory {
        &self.memory
    }
    pub fn point_id(&self) -> Option<super::program_point::ProgramPointId> {
        self.point.id()
    }
}
#[derive(Clone)]
enum FieldStorage {
    Input(NativeResourceArguments),
    Retained(Arc<[StoredResourceField]>),
}
impl FieldStorage {
    fn shares_with(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Input(left), Self::Input(right)) => Arc::ptr_eq(left, right),
            (Self::Retained(left), Self::Retained(right)) => Arc::ptr_eq(left, right),
            _ => false,
        }
    }
}
impl AsRef<ResourceFieldValues> for ResourceFieldValues {
    fn as_ref(&self) -> &ResourceFieldValues {
        self
    }
}
impl Default for ResourceFieldValues {
    fn default() -> Self {
        Self::from(Vec::<AlgebraicValue>::new())
    }
}
impl ResourceFieldValues {
    pub fn len(&self) -> usize {
        match &self.0.values {
            FieldStorage::Input(values) => values.len(),
            FieldStorage::Retained(values) => values.len(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn get(&self, index: usize) -> Option<ResourceFieldValue<'_>> {
        match &self.0.values {
            FieldStorage::Input(values) => values.get(index).map(ResourceFieldValue::from),
            FieldStorage::Retained(values) => values.get(index).map(StoredResourceField::native),
        }
    }
    pub fn first(&self) -> Option<ResourceFieldValue<'_>> {
        self.get(0)
    }
    pub fn last(&self) -> Option<ResourceFieldValue<'_>> {
        self.len().checked_sub(1).and_then(|index| self.get(index))
    }
    pub(crate) fn fixed_values<const N: usize>(&self) -> Option<[ResourceFieldValue<'_>; N]> {
        (self.len() == N).then(|| std::array::from_fn(|index| self.get(index).unwrap()))
    }
    pub fn iter(&self) -> ResourceFieldIter<'_> {
        ResourceFieldIter {
            values: self,
            range: 0..self.len(),
        }
    }
    /// Field `index` as it is stored, borrowed; see [`ResourceFieldRoot`].
    pub(crate) fn root(&self, index: usize) -> Option<ResourceFieldRoot<'_>> {
        match &self.0.values {
            FieldStorage::Input(values) => values
                .get(index)
                .map(|value| ResourceFieldRoot::Input(value.into())),
            FieldStorage::Retained(values) => values.get(index).map(StoredResourceField::root),
        }
    }
    /// Every field as it is stored, in order.
    pub fn roots(&self) -> impl ExactSizeIterator<Item = ResourceFieldRoot<'_>> {
        (0..self.len()).map(|index| self.root(index).expect("field index in range"))
    }
    pub fn program_value(&self, index: usize) -> Option<ExecutionValue> {
        match &self.0.values {
            FieldStorage::Retained(values) => match values.get(index)? {
                StoredResourceField::Program(value) => Some(value.clone().into_value()),
                StoredResourceField::Input(AlgebraicValue::Program(value)) => {
                    Some(value.clone().into())
                }
                _ => None,
            },
            FieldStorage::Input(values) => match values.get(index)? {
                AlgebraicValue::Program(value) => Some(value.clone().into()),
                _ => None,
            },
        }
    }
    pub fn stored_field(&self, index: usize) -> Option<StoredResourceField> {
        match &self.0.values {
            FieldStorage::Input(values) => {
                values.get(index).cloned().map(StoredResourceField::Input)
            }
            FieldStorage::Retained(values) => values.get(index).cloned(),
        }
    }
    pub fn from_stored(values: impl IntoIterator<Item = StoredResourceField>) -> Self {
        Self::new(FieldStorage::Retained(values.into_iter().collect()))
    }
    /// Values minted by the existing typed field producers. Native public
    /// inputs use `From<NativeResourceArguments>` and retain their admission checks.
    pub(crate) fn from_minted(values: Vec<AlgebraicValue>) -> Self {
        Self::from_stored(values.into_iter().map(StoredResourceField::from_minted))
    }
    pub fn retained_program(&self, index: usize) -> Option<&ExecutionValue> {
        self.retained_program_slot(index)
            .map(RetainedProgramValue::value)
    }
    /// The pointer in program field `index`, borrowed: a native pointer, or a
    /// retained handle that is its own written pointer. Only a retained
    /// pointer whose export builds a new handle reads the compatibility output.
    pub fn pointer(&self, index: usize) -> Option<&Pointer> {
        let value = match &self.0.values {
            FieldStorage::Input(values) => values.get(index)?,
            FieldStorage::Retained(values) => match values.get(index)? {
                StoredResourceField::Input(value) => value,
                StoredResourceField::Program(value) => return retained_pointer(value),
                _ => return None,
            },
        };
        match value {
            AlgebraicValue::Program(ProgramValue::Pointer(pointer)) => Some(pointer),
            _ => None,
        }
    }
    /// The pointer fields, in order, borrowed as by [`Self::pointer`].
    pub(crate) fn pointers(&self) -> impl Iterator<Item = &Pointer> {
        (0..self.len()).filter_map(|index| self.pointer(index))
    }
    /// The pointer of a one-field list.
    pub fn only_pointer(&self) -> Option<&Pointer> {
        (self.len() == 1).then(|| self.pointer(0)).flatten()
    }
    pub fn retained_program_slot(&self, index: usize) -> Option<&RetainedProgramValue> {
        match &self.0.values {
            FieldStorage::Retained(values) => match values.get(index)? {
                StoredResourceField::Program(value) => Some(value),
                _ => None,
            },
            _ => None,
        }
    }
    pub(crate) fn integer_term(&self, index: usize) -> Option<StoredIntegerTerm> {
        let value = match &self.0.values {
            FieldStorage::Input(values) => values.get(index)?,
            FieldStorage::Retained(values) => match values.get(index)? {
                StoredResourceField::Integer(root) => {
                    return StoredIntegerTerm::from_root(root.clone());
                }
                StoredResourceField::Input(value) => value,
                _ => return None,
            },
        };
        match value {
            AlgebraicValue::Integer(value) => Some(value.clone().into()),
            _ => None,
        }
    }

    pub(crate) fn retained_integer(&self, index: usize) -> Option<&KernelTerm> {
        match &self.0.values {
            FieldStorage::Retained(values) => match values.get(index)? {
                StoredResourceField::Integer(root) => Some(root),
                _ => None,
            },
            _ => None,
        }
    }
    pub(crate) fn retained_algebraic(&self, index: usize) -> Option<&KernelTerm> {
        match &self.0.values {
            FieldStorage::Retained(values) => match values.get(index)? {
                StoredResourceField::Algebraic(root) => Some(root),
                _ => None,
            },
            _ => None,
        }
    }
    /// The key of a variable or nonempty constructor held by this field.
    pub(super) fn held_algebraic_key(&self, index: usize) -> Option<AlgebraicStorageKey> {
        let supported = match self.retained_algebraic(index) {
            Some(root) => match root.node() {
                KernelTermNode::Variable(_) => true,
                KernelTermNode::Constructor(constructor) => !constructor.fields.is_empty(),
                _ => false,
            },
            None => match self.get(index)? {
                ResourceFieldValue::Algebraic(term) => match &term.node {
                    AlgebraicTermNode::Variable(_) => true,
                    AlgebraicTermNode::Constructor { fields, .. } => !fields.is_empty(),
                    _ => false,
                },
                _ => false,
            },
        };
        if !supported {
            return None;
        }
        if let Some(keys) = self.0.keys.get() {
            return match keys.get(index)? {
                FieldKey::Algebraic(key) => Some(key.clone()),
                _ => None,
            };
        }
        // A new field list may still hold this value. Read only the
        // selected field's key before its list-wide keys are cached.
        let key = match &self.0.values {
            FieldStorage::Input(values) => FieldKey::native(values.get(index)?),
            FieldStorage::Retained(values) => values.get(index)?.key(),
        };
        match key {
            FieldKey::Algebraic(key) => Some(key),
            _ => None,
        }
    }
    pub fn to_vec(&self) -> Vec<AlgebraicValue> {
        self.iter().map(ResourceFieldValue::into_native).collect()
    }
    /// Whole-list native APIs pay only for their explicitly selected output.
    /// There is no parallel cached native list beside the retained fields.
    pub fn native_values(&self) -> Cow<'_, [AlgebraicValue]> {
        match &self.0.values {
            FieldStorage::Input(values) => Cow::Borrowed(values),
            FieldStorage::Retained(_) => Cow::Owned(self.to_vec()),
        }
    }
    pub(crate) fn matches_schema(&self, schema: &ResourceFieldSchema) -> bool {
        self.len() == schema.fields().len()
            && self
                .roots()
                .zip(schema.fields())
                .all(|(root, (_, ty))| root.matches_type(&ty.value_type()))
    }
    fn new(values: FieldStorage) -> Self {
        Self(
            Arc::new(FieldData {
                values,
                keys: Default::default(),
                moment: None,
            }),
            InstanceMark::default(),
        )
    }

    pub(in crate::kernel) fn mark(&self) -> InstanceMark {
        self.1
    }

    pub(in crate::kernel) fn with_mark(mut self, mark: InstanceMark) -> Self {
        self.1 = mark;
        self
    }

    /// The memory state this resource is described in, if it names one.
    pub fn moment(&self) -> Option<&ResourceMoment> {
        self.0.moment.as_ref()
    }

    /// The same arguments, described in `moment`. Shares the argument list.
    pub(in crate::kernel) fn with_moment(&self, moment: Option<ResourceMoment>) -> Self {
        Self(
            Arc::new(FieldData {
                values: self.0.values.clone(),
                keys: Default::default(),
                moment,
            }),
            self.1,
        )
    }

    /// Whether both descriptions name the same memory state, or neither names
    /// one. Equal arguments alone do not make two descriptions equal.
    pub(in crate::kernel) fn same_moment(&self, other: &Self) -> bool {
        self.moment() == other.moment()
    }

    fn keys(&self) -> &[FieldKey] {
        self.0.keys.get_or_init(|| match &self.0.values {
            FieldStorage::Input(values) => values.iter().map(FieldKey::native).collect(),
            FieldStorage::Retained(values) => values.iter().map(StoredResourceField::key).collect(),
        })
    }

    pub fn shares_storage_with(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
            || (self.0.values.shares_with(&other.0.values) && self.same_moment(other))
    }
}
impl From<NativeResourceArguments> for ResourceFieldValues {
    fn from(values: NativeResourceArguments) -> Self {
        Self::new(FieldStorage::Input(values))
    }
}
impl From<&[AlgebraicValue]> for ResourceFieldValues {
    fn from(values: &[AlgebraicValue]) -> Self {
        values.to_vec().into()
    }
}
impl From<Vec<AlgebraicValue>> for ResourceFieldValues {
    fn from(values: Vec<AlgebraicValue>) -> Self {
        NativeResourceArguments::from(values).into()
    }
}
impl<const N: usize> From<[AlgebraicValue; N]> for ResourceFieldValues {
    fn from(values: [AlgebraicValue; N]) -> Self {
        Vec::from(values).into()
    }
}
impl FromIterator<AlgebraicValue> for ResourceFieldValues {
    fn from_iter<T: IntoIterator<Item = AlgebraicValue>>(values: T) -> Self {
        values
            .into_iter()
            .collect::<NativeResourceArguments>()
            .into()
    }
}
impl std::fmt::Debug for ResourceFieldValues {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}
impl PartialEq for ResourceFieldValues {
    fn eq(&self, other: &Self) -> bool {
        if self.shares_storage_with(other) {
            return true;
        }
        if !self.same_moment(other) {
            return false;
        }
        match (&self.0.values, &other.0.values) {
            (FieldStorage::Input(left), FieldStorage::Input(right)) => left == right,
            _ => self.len() == other.len() && self.keys() == other.keys(),
        }
    }
}
impl Eq for ResourceFieldValues {}
impl Ord for ResourceFieldValues {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if self.shares_storage_with(other) {
            return std::cmp::Ordering::Equal;
        }
        match (&self.0.values, &other.0.values) {
            (FieldStorage::Input(left), FieldStorage::Input(right)) => left.cmp(right),
            _ => self.keys().cmp(other.keys()),
        }
        .then_with(|| self.moment().cmp(&other.moment()))
    }
}
impl PartialOrd for ResourceFieldValues {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Hash for ResourceFieldValues {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.len().hash(state);
        for key in self.keys() {
            key.hash(state);
        }
        if let Some(moment) = self.moment() {
            moment.hash(state);
        }
    }
}
impl PartialEq<[AlgebraicValue]> for ResourceFieldValues {
    fn eq(&self, other: &[AlgebraicValue]) -> bool {
        match &self.0.values {
            FieldStorage::Input(values) => values.as_ref() == other,
            _ => {
                self.len() == other.len()
                    && self
                        .keys()
                        .iter()
                        .zip(other)
                        .all(|(key, value)| *key == FieldKey::native(value))
            }
        }
    }
}
impl<const N: usize> PartialEq<[AlgebraicValue; N]> for ResourceFieldValues {
    fn eq(&self, other: &[AlgebraicValue; N]) -> bool {
        self == other.as_slice()
    }
}
impl PartialEq<Vec<AlgebraicValue>> for ResourceFieldValues {
    fn eq(&self, other: &Vec<AlgebraicValue>) -> bool {
        self == other.as_slice()
    }
}
impl PartialEq<NativeResourceArguments> for ResourceFieldValues {
    fn eq(&self, other: &NativeResourceArguments) -> bool {
        self == other.as_ref()
    }
}

impl From<&ResourceFieldValues> for ResourceFieldValues {
    fn from(values: &ResourceFieldValues) -> Self {
        values.clone()
    }
}
pub struct ResourceFieldIter<'a> {
    values: &'a ResourceFieldValues,
    range: std::ops::Range<usize>,
}
impl<'a> Iterator for ResourceFieldIter<'a> {
    type Item = ResourceFieldValue<'a>;
    fn next(&mut self) -> Option<Self::Item> {
        self.range.next().and_then(|index| self.values.get(index))
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.range.size_hint()
    }
}
impl DoubleEndedIterator for ResourceFieldIter<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.range
            .next_back()
            .and_then(|index| self.values.get(index))
    }
}
impl ExactSizeIterator for ResourceFieldIter<'_> {}
impl<'a> IntoIterator for &'a ResourceFieldValues {
    type Item = ResourceFieldValue<'a>;
    type IntoIter = ResourceFieldIter<'a>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<'a> From<&ResourceFieldValue<'a>> for ResourceFieldValue<'a> {
    fn from(value: &ResourceFieldValue<'a>) -> Self {
        *value
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms as roots;
    use crate::kernel::{KernelType, MachineBinaryOp, MachineIntegerType, VerificationSession};

    fn schema(ty: ProgramType) -> ResourceFieldSchema {
        ResourceFieldSchema::new(vec![("value".into(), ResourceFieldType::Program(ty))]).unwrap()
    }
    fn instance(fields: ResourceFieldValues, ty: ProgramType) -> ResourceInstance {
        ResourceInstance::new(
            InstanceId::from_variable(Variable(10993301)),
            "FieldBox".into(),
            vec![].into(),
            schema(ty),
            fields,
        )
        .unwrap()
    }
    fn hash(value: &impl Hash) -> u64 {
        use std::hash::Hasher;
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        value.hash(&mut hasher);
        hasher.finish()
    }

    #[test]
    fn field_views_preserve_native_identity_order_hash_and_debug() {
        let _session = VerificationSession::enter();
        let word = roots::uint32_var(Variable(10993302));
        let call = |arg| {
            AlgebraicValue::Program(roots::uint32_value(roots::click_call(
                "field_input",
                vec![arg],
                crate::kernel::DeclaredResultType::int32(),
            )))
        };
        let values = vec![
            call(PureFunctionArgument::from(roots::uint32_value(
                word.clone(),
            ))),
            call(PureFunctionArgument::from(roots::shared_machine(
                MachineIntegerType::UInt32,
                word,
            ))),
            AlgebraicValue::Program(crate::kernel::test_terms::bool_literal_value(
                crate::kernel::MachineIntegerType::UInt8,
                2,
            )),
            AlgebraicValue::Program(crate::kernel::float32(
                crate::kernel::FloatWord::uint32_bits(0x7fc00123),
            )),
            AlgebraicValue::Program(crate::kernel::float64(
                crate::kernel::FloatWord::uint64_bits(0x8000000000000000),
            )),
            AlgebraicValue::Integer(IntegerTerm::Variable(Variable(10993303))),
            AlgebraicValue::Program(ProgramValue::typed_pointer(
                Address::symbolic(Variable(10993304)),
                ProgramType::Int32.ptr(),
            )),
        ];
        for a in &values {
            let native: NativeResourceArguments = vec![a.clone()].into();
            let fields = ResourceFieldValues::from(native.clone());
            let written = ResourceFieldValues::from_stored([StoredResourceField::Input(a.clone())]);
            assert_eq!(fields, written);
            assert_eq!(hash(&fields), hash(&written));
            assert_eq!(format!("{fields:?}"), format!("{native:?}"));
            assert_eq!(fields.get(0).unwrap().into_native(), *a);
            for b in &values {
                let other: NativeResourceArguments = vec![b.clone()].into();
                let stored = ResourceFieldValues::from(other.clone());
                assert_eq!(fields == stored, native == other);
                assert_eq!(fields.cmp(&stored), native.cmp(&other));
            }
        }
        let value = AlgebraicValue::Program(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::variable(Variable(10993305)),
        ));
        let fields = ResourceFieldValues::from(vec![value.clone()]);
        let minted = ResourceFieldValues::from_minted(vec![value]);
        assert_eq!(fields, minted);
        assert_eq!(hash(&fields), hash(&minted));
    }

    #[test]
    fn field_projection_retains_the_existing_program_producer() {
        let _session = VerificationSession::enter();
        let fields = ResourceFieldValues::from_minted(vec![AlgebraicValue::Program(
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::variable(Variable(10993306))),
        )]);
        let root = fields.program_value(0).unwrap().shared().unwrap().clone();
        let value = instance(fields, ProgramType::UInt32);
        assert!(
            !root.has_cached_native_argument(),
            "schema checking should read the root type"
        );
        assert!(value.fields.shares_storage_with(&value.clone().fields));
        let state = ExecutionState::new().with_resource_context(
            ResourceContext::new()
                .unchecked_with_fact(ResourceFact::own(Resource::Instance(value))),
        );
        let expression = SpecExpression::ResourceField {
            projection: ResourceFieldProjection {
                identity: InstanceId::from_variable(Variable(10993301)).into(),
                children: vec![],
                field_name: None,
                field_index: 0,
                at_entry: false,
            },
            program_type: ProgramType::UInt32,
        };
        let result = crate::kernel::program_evaluate_retained_spec_expression(
            &state,
            &expression,
            None,
            &PureFactContext::new(),
        )
        .unwrap();
        assert_eq!(result.value, root);
    }

    #[test]
    fn substitution_keeps_program_field_roots_for_changed_and_unchanged_values() {
        for ty in [
            ProgramType::Int8,
            ProgramType::UInt8,
            ProgramType::Int16,
            ProgramType::UInt16,
            ProgramType::Int32,
            ProgramType::UInt32,
        ] {
            let _session = VerificationSession::enter();
            let format = MachineIntegerType::from_program_type(ty).unwrap();
            let wrap = |root| roots::machine_value(format, root);
            let variable = Variable(10993307);
            let fields = ResourceFieldValues::from_minted(vec![AlgebraicValue::Program(wrap(
                roots::machine_variable(format, variable),
            ))]);
            let root = fields.program_value(0).unwrap().shared().unwrap().clone();
            let proposition = Proposition::ResourceViewable {
                point: Default::default(),
                memory: SymbolicMemory::new(),
                resource: Box::new(Resource::Instance(instance(fields, ty))),
            };
            for (from, expected) in [
                (
                    Variable(10993308),
                    wrap(roots::machine_variable(format, variable)),
                ),
                (variable, wrap(roots::machine_literal(format, 7))),
            ] {
                let mapped = crate::kernel::substitute_int32_variable_in_proposition(
                    &proposition,
                    from,
                    roots::stored(roots::int32_literal(7)),
                );
                let Proposition::ResourceViewable { resource, .. } = mapped else {
                    unreachable!()
                };
                let Resource::Instance(value) = *resource else {
                    unreachable!()
                };
                let result = value.fields().program_value(0).unwrap();
                assert!(result.shared().is_some());
                assert_eq!(result.native().as_ref(), &expected, "{ty:?}");
                if from != variable {
                    assert_eq!(result.shared(), Some(&root));
                }
            }
        }
    }

    #[test]
    fn logical_field_storage_keeps_integer_children_retained() {
        for algebraic in [false, true] {
            let _session = VerificationSession::enter();
            let child: SharedIntegerTerm = IntegerTerm::Add(
                IntegerTerm::var(Variable(10993501)).into(),
                IntegerTerm::constant_i64(7).into(),
            )
            .into();
            let weak = child.downgrade();
            let expression = IntegerTerm::Multiply(child.clone(), child);
            let (value, ty) = if algebraic {
                let ty =
                    KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]).algebraic_type;
                (
                    AlgebraicValue::Algebraic(AlgebraicTerm {
                        algebraic_type: ty.clone(),
                        node: AlgebraicTermNode::Constructor {
                            variant: "Arm".into(),
                            fields: vec![AlgebraicValue::Integer(expression)],
                        },
                    }),
                    ResourceFieldType::Algebraic(ty),
                )
            } else {
                (
                    AlgebraicValue::Integer(expression),
                    ResourceFieldType::Integer,
                )
            };
            let fields = ResourceFieldValues::from_minted(vec![value]);
            let schema = ResourceFieldSchema::new(vec![("value".into(), ty)]).unwrap();
            assert!(fields.matches_schema(&schema));
            assert!(
                weak.upgrade()
                    .is_some_and(|root| !root.has_cached_native_argument()),
                "algebraic={algebraic}"
            );
        }
    }

    /// One value has one field identity whichever form it arrives in: a
    /// native input, the root its import retains, and the native list a
    /// caller rebuilds from that root's export. Exact resource indexes and
    /// framing look fields up by this identity, so two identities for one
    /// value would turn an exact hit into a miss.
    #[test]
    fn a_field_value_has_one_identity_as_input_root_and_rebuilt_export() {
        let _session = VerificationSession::enter();
        let word = roots::uint32_var(Variable(10993401));
        let call = |arg| {
            AlgebraicValue::Program(roots::uint32_value(roots::click_call(
                "field_identity",
                vec![arg],
                crate::kernel::DeclaredResultType::int32(),
            )))
        };
        let values = vec![
            (
                "literal",
                AlgebraicValue::Program(ProgramValue::UInt32(
                    crate::kernel::RetainedUInt32::literal(7),
                )),
            ),
            (
                "variable",
                AlgebraicValue::Program(roots::uint32_value(word.clone())),
            ),
            (
                "pointer",
                AlgebraicValue::Program(ProgramValue::typed_pointer(
                    Address::symbolic(Variable(10993402)),
                    ProgramType::Int32.ptr(),
                )),
            ),
            (
                "boolean",
                AlgebraicValue::Program(ProgramValue::bool_constant(true)),
            ),
            (
                "float",
                AlgebraicValue::Program(crate::kernel::float32(
                    crate::kernel::FloatWord::uint32_bits(0x3f800000),
                )),
            ),
            (
                "call result over a written word",
                call(PureFunctionArgument::from(roots::uint32_value(
                    word.clone(),
                ))),
            ),
            (
                "call result over a shared word",
                call(PureFunctionArgument::from(roots::shared_machine(
                    MachineIntegerType::UInt32,
                    word,
                ))),
            ),
            (
                "integer",
                AlgebraicValue::Integer(IntegerTerm::Add(
                    IntegerTerm::var(Variable(10993403)).into(),
                    IntegerTerm::constant_i64(1).into(),
                )),
            ),
        ];
        for (case, value) in values {
            let input = ResourceFieldValues::from(vec![value.clone()]);
            let root = ResourceFieldValues::from_minted(vec![value.clone()]);
            let rebuilt = ResourceFieldValues::from(vec![root.get(0).unwrap().into_native()]);
            for (form, other) in [("root", &root), ("rebuilt export", &rebuilt)] {
                assert_eq!(&input, other, "{case}: input and {form}");
                assert_eq!(hash(&input), hash(other), "{case}: input and {form} hash");
                assert_eq!(
                    input.cmp(other),
                    std::cmp::Ordering::Equal,
                    "{case}: input and {form} order"
                );
            }
        }
        // A call result as execution retains it: a machine `Call` root.
        // `ProgramStorageKey::for_value` keys it by its captured
        // application when it has one, else by its conversion leaf, while
        // the native export a caller rebuilds is keyed by its written word.
        let word = roots::shared_machine(
            MachineIntegerType::UInt32,
            roots::uint32_var(Variable(10993404)),
        );
        for (case, argument) in [
            (
                "captured call result",
                crate::kernel::ApplicationSlot::new(PureFunctionArgument::from(word.clone())),
            ),
            (
                "written call result",
                crate::kernel::ApplicationSlot::scalar_fixture(ProgramValue::UInt32(
                    crate::kernel::RetainedUInt32::variable(Variable(10993404)),
                )),
            ),
        ] {
            let application =
                SharedPureApplication::slot_fixture("field_identity_result".into(), &[argument]);
            let root =
                KernelTermImport::default().machine_call(MachineIntegerType::UInt32, &application);
            assert!(matches!(root.node(), KernelTermNode::Call { .. }), "{case}");
            assert_eq!(
                root.captured_machine_application().is_some(),
                case == "captured call result",
                "{case}: the `for_value` branch under test"
            );
            let retained = ResourceFieldValues::from_stored([StoredResourceField::from_program(
                ExecutionValue::Shared(root),
            )]);
            let exported = retained.get(0).unwrap().into_native();
            let input = ResourceFieldValues::from(vec![exported.clone()]);
            let rebuilt = ResourceFieldValues::from_minted(vec![exported]);
            for (form, other) in [
                ("retained root", &retained),
                ("reimported export", &rebuilt),
            ] {
                assert_eq!(&input, other, "{case}: export and {form}");
                assert_eq!(hash(&input), hash(other), "{case}: export and {form} hash");
            }
        }
    }

    #[test]
    fn native_logical_field_inputs_keep_their_admission_and_identity() {
        let _session = VerificationSession::enter();
        let ty = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]).algebraic_type;
        let invalid = AlgebraicValue::Algebraic(AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Constructor {
                variant: "Missing".into(),
                fields: vec![],
            },
        });
        let schema = ResourceFieldSchema::new(vec![(
            "value".into(),
            ResourceFieldType::Algebraic(ty.clone()),
        )])
        .unwrap();
        let fields = ResourceFieldValues::from(vec![invalid]);
        assert!(!fields.matches_schema(&schema));
        let values = vec![
            AlgebraicValue::Integer(IntegerTerm::Add(
                IntegerTerm::var(Variable(10993502)).into(),
                IntegerTerm::constant_i64(7).into(),
            )),
            AlgebraicValue::Algebraic(AlgebraicTerm {
                algebraic_type: ty,
                node: AlgebraicTermNode::Variable(Variable(10993503)),
            }),
        ];
        let native: NativeResourceArguments = values.clone().into();
        let retained = ResourceFieldValues::from_minted(values);
        let written = ResourceFieldValues::from(native.clone());
        assert_eq!(retained, written);
        assert_eq!(hash(&retained), hash(&written));
        assert_eq!(format!("{retained:?}"), format!("{native:?}"));
    }

    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/kernel/primitives/resource_fields.rs");
    }
}

#[cfg(test)]
mod pointer_view_tests {
    use super::*;
    use crate::kernel::{KernelTermImport, Pointer};

    fn pointers() -> Vec<Pointer> {
        let address = |variable| Address::symbolic(Variable(variable));
        let plain = Pointer::new(address(1_099_400), ProgramType::Int32.ptr());
        vec![
            plain.clone(),
            plain.clone().with_type(ProgramType::Void.ptr()),
            plain.clone().with_test_provenance(address(1_099_401)),
            plain.clone().with_address(Address::new(
                AddressBase::Symbolic(Variable(1_099_402)),
                AddressOffset::constant(8),
            )),
            plain.with_element_count(crate::kernel::test_terms::uint64_var(Variable(1_099_403))),
        ]
    }

    /// A shared pointer handle is borrowed as its written pointer exactly
    /// when its export returns the handle itself, and the borrow is that
    /// handle.
    #[test]
    fn a_written_pointer_view_is_the_handle_its_export_keeps() {
        let _session = crate::kernel::VerificationSession::enter();
        let mut borrowed = 0;
        for pointer in pointers() {
            let root = KernelTermImport::default().argument(&PureFunctionArgument::from(
                ProgramValue::Pointer(pointer.clone()),
            ));
            let shared = root.pointer_payload().expect("retained pointer");
            let exported = shared.export();
            let keeps = exported
                .as_ref()
                .is_ok_and(|exported| exported.shared() == shared);
            let view = shared.written_view();
            assert_eq!(view.is_some(), keeps, "{pointer:?}");
            if let Some(view) = view {
                borrowed += 1;
                assert!(view.shared() == shared, "{pointer:?}");
                assert_eq!(view, &pointer, "{pointer:?}");
            }
        }
        assert!(borrowed > 0, "no written pointer was borrowed");
    }

    /// A retained shared pointer value is read as the pointer its
    /// compatibility export gives, and a pointer type accepts it exactly as
    /// it accepts that export.
    #[test]
    fn a_retained_pointer_value_reads_its_exported_pointer() {
        let _session = crate::kernel::VerificationSession::enter();
        let mut borrowed = 0;
        for pointer in pointers() {
            let native = ProgramValue::Pointer(pointer.clone());
            let root =
                KernelTermImport::default().argument(&PureFunctionArgument::from(native.clone()));
            let value = ExecutionValue::Shared(root.clone());
            let exported = value.clone().into_native();
            let ProgramValue::Pointer(expected) = &exported else {
                panic!("pointer export {pointer:?}");
            };
            assert_eq!(value.pointer(), Some(expected), "{pointer:?}");
            borrowed += usize::from(
                root.pointer_payload()
                    .and_then(crate::kernel::SharedPointer::written_view)
                    .is_some(),
            );
            for ty in [
                ProgramType::Int32.ptr(),
                ProgramType::Void.ptr(),
                ProgramType::UInt8.ptr(),
            ] {
                assert_eq!(
                    ty.accepts_pointer(value.pointer().unwrap()),
                    ty.accepts(&exported),
                    "{ty:?} {pointer:?}"
                );
            }
        }
        assert!(borrowed > 0, "no retained pointer was borrowed");
    }

    /// A pointer field reads the same pointer as its compatibility output,
    /// for native inputs and retained shared roots alike.
    #[test]
    fn a_pointer_field_reads_the_compatibility_pointer() {
        let _session = crate::kernel::VerificationSession::enter();
        for pointer in pointers() {
            let native = ProgramValue::Pointer(pointer.clone());
            let root =
                KernelTermImport::default().argument(&PureFunctionArgument::from(native.clone()));
            for fields in [
                ResourceFieldValues::from(vec![AlgebraicValue::Program(native.clone())]),
                ResourceFieldValues::from_stored([StoredResourceField::from_program(
                    ExecutionValue::Shared(root.clone()),
                )]),
            ] {
                let Some(ResourceFieldValue::Program(ProgramValue::Pointer(expected))) =
                    fields.get(0)
                else {
                    panic!("pointer field {pointer:?}");
                };
                assert_eq!(fields.pointer(0), Some(expected), "{pointer:?}");
                assert_eq!(fields.only_pointer(), Some(expected), "{pointer:?}");
                assert_eq!(fields.pointer(1), None);
            }
            let two = ResourceFieldValues::from(vec![
                AlgebraicValue::Program(native.clone()),
                AlgebraicValue::Program(native),
            ]);
            assert_eq!(two.only_pointer(), None);
            assert!(two.pointer(1).is_some());
        }
        let integer = ResourceFieldValues::from_stored([StoredResourceField::from_program(
            ExecutionValue::Shared(KernelTerm::machine_word(
                crate::kernel::MachineIntegerType::Int32,
                7,
            )),
        )]);
        assert_eq!(integer.pointer(0), None);
    }
}
