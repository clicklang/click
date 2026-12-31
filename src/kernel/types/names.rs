//! Named program carriers must stay Copy, including the parameter of a slice.
//! The four-byte slot is a process-local locator. No slot number participates
//! in ordering, diagnostics, layout spellings or content fingerprints.
use super::value_layouts::{self, ValueLayout};
use super::{AlgebraicSchemas, TypeApplication};
use crate::kernel::{
    ABSTRACT_VALUE_WIDTH, AlgebraicType, AlgebraicVariantType, KernelTerm, MachineOperandView,
    ProgramExpression,
};
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap};
use std::hash::{Hash, Hasher};
use std::sync::{LazyLock, Mutex};

/// An abstract parameter, a keyed symbolic layout, an opaque library
/// instance, or a complete program datatype such as a Rust enum.
#[derive(Clone, Copy, Eq, PartialEq)]
pub struct TypeParameterName(u32);

struct Carrier {
    ty: AlgebraicType,
    // An opaque pointer-valued match cannot serve as a native address.
    // Index the one constructor that can provide its fields directly.
    pointer_product: bool,
    layout_name: Option<String>,
    /// The name with its type arguments, which select the size, for a type
    /// that has some.
    instance_name: Option<String>,
}

impl Carrier {
    fn name(&self) -> &str {
        match self.ty.primitive_instance() {
            Some(_) => self.instance_name(),
            None => self.ty.name(),
        }
    }

    fn instance_name(&self) -> &str {
        self.instance_name
            .as_deref()
            .unwrap_or_else(|| self.ty.name())
    }

    // The same logical type can introduce fields with different declared
    // object classes. Program carriers must reproduce the declaration.
    fn key(&self) -> (&AlgebraicType, &AlgebraicSchemas, &Option<String>) {
        (&self.ty, &self.ty.schemas, &self.layout_name)
    }
}

impl Hash for TypeParameterName {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.carrier().key().hash(state);
    }
}

impl Ord for TypeParameterName {
    fn cmp(&self, other: &Self) -> Ordering {
        if self == other {
            Ordering::Equal
        } else {
            self.carrier().key().cmp(&other.carrier().key())
        }
    }
}

impl PartialOrd for TypeParameterName {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl std::fmt::Debug for TypeParameterName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "type {}", self.term_name())
    }
}

#[derive(Default)]
struct Names {
    // Only the program carriers need process lifetime. Other type handles
    // and declarations are reclaimed by the weak pools.
    carriers: Vec<&'static Carrier>,
    rigid: BTreeMap<String, TypeParameterName>,
    // Index by the interned root's cached hash. No key operation under
    // this lock may resolve a nested program name through the registry.
    structural: HashMap<(AlgebraicType, AlgebraicSchemas), TypeParameterName>,
    keyed: BTreeMap<String, TypeParameterName>,
    instances: BTreeMap<String, TypeParameterName>,
}

impl Names {
    fn insert(
        &mut self,
        ty: AlgebraicType,
        layout_name: Option<String>,
        instance_name: Option<String>,
    ) -> TypeParameterName {
        let slot = u32::try_from(self.carriers.len()).expect("program type identity exhausted");
        use crate::kernel::AlgebraicValueType::{ObjectPointer, Program};
        let pointer_product = matches!(ty.variants(), [only] if only.fields.iter().any(|field| {
            crate::instrumentation::record_deterministic_work(1);
            matches!(field, Program(ty) | ObjectPointer(ty, _) if ty.is_thin_pointer())
        }));
        self.carriers.push(Box::leak(Box::new(Carrier {
            ty,
            pointer_product,
            layout_name,
            instance_name,
        })));
        TypeParameterName(slot)
    }

    fn lookup(&self, ty: &AlgebraicType) -> Option<TypeParameterName> {
        crate::instrumentation::record_deterministic_work(1);
        self.find(ty)
    }

    fn find(&self, ty: &AlgebraicType) -> Option<TypeParameterName> {
        if ty.is_parameter() {
            self.rigid.get(ty.name()).copied()
        } else {
            self.structural
                .get(&(ty.clone(), ty.schemas.clone()))
                .copied()
        }
    }
}

static NAMES: LazyLock<Mutex<Names>> = LazyLock::new(Mutex::default);

impl TypeParameterName {
    fn carrier(self) -> &'static Carrier {
        NAMES.lock().expect("type parameter names").carriers[self.0 as usize]
    }

    pub fn intern(name: &str) -> Self {
        Self::of(&AlgebraicType::parameter(name.to_owned()))
    }

    /// Preserve a layout's written name while distinguishing its size and
    /// alignment terms by the layout's content.
    pub(crate) fn intern_keyed(name: &str, key: &str) -> Self {
        let term_name = format!("{name}@{key}");
        let mut names = NAMES.lock().expect("type parameter names");
        crate::instrumentation::record_deterministic_work(1);
        if let Some(known) = names.keyed.get(&term_name) {
            return *known;
        }
        let id = names.insert(
            AlgebraicType::parameter(name.to_owned()),
            Some(term_name.clone()),
            None,
        );
        names.keyed.insert(term_name, id);
        id
    }

    pub(in crate::kernel) fn pointer_product(
        self,
    ) -> Option<(&'static AlgebraicType, &'static AlgebraicVariantType)> {
        let carrier = self.carrier();
        carrier
            .pointer_product
            .then(|| (&carrier.ty, &carrier.ty.variants()[0]))
    }

    pub fn term_name(self) -> &'static str {
        let carrier = self.carrier();
        carrier
            .layout_name
            .as_deref()
            .unwrap_or_else(|| carrier.instance_name())
    }

    pub fn of(ty: &AlgebraicType) -> Self {
        if let Some(known) = NAMES.lock().expect("type parameter names").lookup(ty) {
            return known;
        }
        // Spelled before the lock: an argument's name resolves through it. The
        // process does this once a type, so no function's work includes it.
        let spelling = crate::instrumentation::without_charging(|| {
            ty.application().map(|app| app.instance_spelling())
        });
        let mut names = NAMES.lock().expect("type parameter names");
        // Another thread may have admitted it since the counted lookup.
        if let Some(known) = names.find(ty) {
            return known;
        }
        let id = names.insert(ty.clone(), None, spelling.clone());
        if ty.is_parameter() {
            names.rigid.insert(ty.name().to_owned(), id);
        } else {
            names
                .structural
                .insert((ty.clone(), ty.schemas.clone()), id);
            if let Some(spelling) = spelling {
                names.instances.entry(spelling).or_insert(id);
            }
        }
        id
    }

    pub fn name(self) -> &'static str {
        self.carrier().name()
    }

    pub fn algebraic_type(self) -> AlgebraicType {
        self.carrier().ty.clone()
    }

    pub(crate) fn carries(ty: &AlgebraicType) -> bool {
        NAMES
            .lock()
            .expect("type parameter names")
            .lookup(ty)
            .is_some()
    }

    pub fn is_enum(self) -> bool {
        !self.carrier().ty.is_rigid()
    }

    pub fn primitive_instance(self) -> Option<&'static TypeApplication> {
        self.carrier().ty.primitive_instance()
    }

    /// The size and alignment the program's compiler gave this datatype.
    fn layout(self) -> Option<ValueLayout> {
        value_layouts::layout_of(&self.carrier().ty)
    }

    /// The bytes a cell of this type holds, or the model's width where only
    /// `sizeof` names them.
    pub fn cell_width(self) -> u32 {
        self.layout()
            .map_or(ABSTRACT_VALUE_WIDTH, |layout| layout.size)
    }

    pub fn cell_alignment(self) -> u32 {
        self.layout()
            .map_or(ABSTRACT_VALUE_WIDTH, |layout| layout.alignment)
    }

    /// Whether `sizeof` alone names this type's size: a type parameter, a
    /// symbolic layout, or a datatype the compiler reported no layout for.
    pub fn has_abstract_size(self) -> bool {
        self.layout().is_none()
    }

    /// Whether this names a type parameter, not a library type or datatype.
    pub fn is_type_parameter(self) -> bool {
        self.carrier().ty.is_parameter()
    }

    /// Return the abstract type named by a `sizeof(T)` operand.
    pub fn of_size_operand(operand: MachineOperandView<'_>) -> Option<Self> {
        let parameter = Self::of_term_name(Self::size_operand_name(operand)?)?;
        parameter.has_abstract_size().then_some(parameter)
    }

    /// The type whose layout terms carry `term_name`: a symbolic layout's
    /// value type by its keyed name, otherwise the type of that name.
    fn of_term_name(term_name: &str) -> Option<Self> {
        let names = NAMES.lock().expect("type parameter names");
        if term_name.contains('@') {
            return names.keyed.get(term_name).copied();
        }
        names
            .rigid
            .get(term_name)
            .or_else(|| names.instances.get(term_name))
            .copied()
    }

    pub(crate) fn matches_size_operand(self, operand: MachineOperandView<'_>) -> bool {
        Self::size_operand_name(operand).is_some_and(|name| name == self.term_name())
    }

    fn size_operand_name(operand: MachineOperandView<'_>) -> Option<&str> {
        let (name, words) = operand.word_call()?;
        if !words.is_empty() {
            return None;
        }
        name.strip_prefix("sizeof<")?.strip_suffix('>')
    }

    pub(crate) fn size_call_name(self) -> String {
        format!("sizeof<{}>", self.term_name())
    }

    pub fn size_expression(self) -> ProgramExpression {
        ProgramExpression::value(crate::kernel::ExecutionValue::Shared(self.size_term()))
    }

    pub fn size_term(self) -> KernelTerm {
        crate::kernel::program_expression::layout_query_root(self.size_call_name())
    }

    fn alignment_call_name(self) -> String {
        format!("alignof<{}>", self.term_name())
    }

    pub fn alignment_expression(self) -> ProgramExpression {
        ProgramExpression::value(crate::kernel::ExecutionValue::Shared(
            crate::kernel::program_expression::layout_query_root(self.alignment_call_name()),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{
        AlgebraicValueType, AlgebraicVariantType, KernelType, ProgramType, TypeApplication,
        VerificationSession,
    };
    use std::mem::size_of;
    use std::sync::Arc;

    fn fingerprint<T: Hash>(key: &T) -> u64 {
        let mut hash = crate::id_hash::FingerprintHasher::default();
        key.hash(&mut hash);
        hash.finish()
    }

    #[test]
    fn the_slot_does_not_leak_into_the_type_language() {
        assert_eq!(size_of::<TypeParameterName>(), 4);
        assert_eq!(size_of::<TypeApplication>(), size_of::<usize>());
        assert_eq!(size_of::<AlgebraicType>(), 2 * size_of::<usize>());
        assert!(size_of::<KernelType>() <= 24);
        assert!(size_of::<ProgramType>() <= 16);

        let z = TypeParameterName::intern("identity::Z");
        let a = TypeParameterName::intern("identity::A");
        assert!(a < z);
        assert_eq!(format!("{a:?}"), "type identity::A");
        let layout = TypeParameterName::intern_keyed("identity::A", "first");
        let another = TypeParameterName::intern_keyed("identity::A", "second");
        assert_eq!(layout.name(), a.name());
        assert_eq!(format!("{layout:?}"), "type identity::A@first");
        assert_ne!(layout, a);
        assert_ne!(another, layout);
        assert_ne!(fingerprint(&layout), fingerprint(&another));
        assert_ne!(layout.cmp(&a), Ordering::Equal);
    }

    #[test]
    fn a_primitive_does_not_rebind_an_abstract_layout_with_the_same_spelling() {
        let name = "identity::Vec<uint32>";
        let parameter = TypeParameterName::intern(name);
        assert!(parameter.has_abstract_size());
        let args = vec![AlgebraicValueType::Program(ProgramType::UInt32)];
        let app = TypeApplication::new("identity::Vec".into(), args);
        let library = AlgebraicType::primitive(app.clone());
        let value = TypeParameterName::of(&library);
        assert_ne!(value, parameter);
        assert_eq!(parameter.name(), value.name());
        assert!(parameter.has_abstract_size());
        assert!(!value.is_type_parameter());
        assert!(library.is_rigid() && !value.is_enum());
        assert_eq!(value.primitive_instance(), Some(&app));
        assert_eq!(library.value_type(), AlgebraicValueType::Application(app));
        assert_eq!(TypeParameterName::intern(name), parameter);
    }

    #[test]
    fn resolving_independent_graphs_uses_the_declaration_and_arguments() {
        let declare = |field| {
            let _session = VerificationSession::enter();
            let arg = AlgebraicValueType::Program(ProgramType::Parameter(
                TypeParameterName::intern("identity::T"),
            ));
            AlgebraicType::single(
                "identity::Wrapper".into(),
                vec![arg],
                Arc::from([AlgebraicVariantType {
                    name: "Wrap".into(),
                    fields: vec![AlgebraicValueType::Program(field)],
                }]),
            )
            .unwrap()
        };
        let left = declare(ProgramType::Int32);
        let right = declare(ProgramType::Int32);
        let other = declare(ProgramType::UInt32);
        assert_eq!(left, right);
        assert_eq!(fingerprint(&left), fingerprint(&right));
        assert_ne!(left, other);
        let name = TypeParameterName::of(&left);
        assert_eq!(name, TypeParameterName::of(&right));
        assert_ne!(name, TypeParameterName::of(&other));
        assert_eq!(name.algebraic_type(), left);
        assert!(name.is_enum());
        assert!(!name.is_type_parameter());
    }
}
