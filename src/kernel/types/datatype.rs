//! A resolved datatype is its nominal application and the selected
//! constructor definition. The schema graph is evidence for elimination.
//! It stays with the handle, outside the logical identity: e.g. two
//! declarations can differ only in the class a pointer field carries.
use super::intern::{Interned, Key, Pool};
use crate::kernel::{AlgebraicValueType, ProgramType, ProgramValue, Variable};
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{Hash, Hasher};
use std::sync::{Arc, LazyLock, Mutex};

#[derive(Clone)]
pub struct AlgebraicType {
    definition: Interned<Definition>,
    pub(in crate::kernel) schemas: Arc<AlgebraicSchemas>,
}

#[derive(Debug, Eq, PartialEq, Hash)]
struct Definition {
    root: AlgebraicValueType,
    variants: Arc<[AlgebraicVariantType]>,
}

impl Key for Definition {
    fn pool() -> &'static Mutex<Pool<Self>> {
        static POOL: LazyLock<Mutex<Pool<Definition>>> = LazyLock::new(Mutex::default);
        &POOL
    }
}

impl Definition {
    fn intern(root: AlgebraicValueType, variants: Arc<[AlgebraicVariantType]>) -> Interned<Self> {
        for variant in variants.iter() {
            crate::instrumentation::record_deterministic_work(
                1 + variant.name.len() + variant.fields.len(),
            );
        }
        Interned::new(Self { root, variants })
    }
}

impl std::fmt::Debug for AlgebraicType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("AlgebraicType")
            .field("rigid", &self.is_rigid())
            .field("name", &self.name())
            .field("arguments", &self.arguments())
            .field("variants", &self.variants())
            .field("schemas", &self.schemas)
            .finish()
    }
}

impl PartialEq for AlgebraicType {
    fn eq(&self, other: &Self) -> bool {
        self.definition == other.definition
    }
}

impl Eq for AlgebraicType {}

impl Hash for AlgebraicType {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.definition.hash(state);
    }
}

impl PartialOrd for AlgebraicType {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for AlgebraicType {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if self == other {
            return std::cmp::Ordering::Equal;
        }
        // Keep the established structural order, independent of the pool.
        (self.is_rigid(), &self.definition.root, self.variants()).cmp(&(
            other.is_rigid(),
            &other.definition.root,
            other.variants(),
        ))
    }
}

impl AlgebraicType {
    /// One declaration with no external dependencies, e.g. a tuple of
    /// program values. Recursive references select the same application.
    pub fn single(
        name: String,
        arguments: Vec<AlgebraicValueType>,
        variants: Arc<[AlgebraicVariantType]>,
    ) -> Option<Self> {
        let root = AlgebraicValueType::application(name, arguments);
        Arc::new(AlgebraicSchemas::new(BTreeMap::from([(
            root.clone(),
            variants,
        )])))
        .resolve(&root)
    }

    pub fn parameter(name: String) -> Self {
        static EMPTY: LazyLock<Arc<AlgebraicSchemas>> =
            LazyLock::new(|| Arc::new(AlgebraicSchemas::new(BTreeMap::new())));
        Self {
            definition: Definition::intern(AlgebraicValueType::Parameter(name), Arc::from([])),
            schemas: EMPTY.clone(),
        }
    }

    pub fn is_rigid(&self) -> bool {
        matches!(self.definition.root, AlgebraicValueType::Parameter(_))
    }

    pub fn name(&self) -> &str {
        match &self.definition.root {
            AlgebraicValueType::Parameter(name) => name,
            AlgebraicValueType::Application(app) => app.name(),
            _ => unreachable!("only parameters and applications resolve to datatypes"),
        }
    }

    pub fn arguments(&self) -> &[AlgebraicValueType] {
        match &self.definition.root {
            AlgebraicValueType::Application(app) => app.arguments(),
            _ => &[],
        }
    }

    pub fn variants(&self) -> &[AlgebraicVariantType] {
        &self.definition.variants
    }

    pub fn shared_variants(&self) -> Arc<[AlgebraicVariantType]> {
        self.definition.variants.clone()
    }

    pub fn value_type(&self) -> AlgebraicValueType {
        self.definition.root.clone()
    }

    pub(in crate::kernel) fn resolve_nested_type(
        &self,
        value_type: &AlgebraicValueType,
    ) -> Option<Self> {
        if let AlgebraicValueType::Parameter(name) = value_type {
            return Some(Self::parameter(name.clone()));
        }
        self.schemas.resolve(value_type)
    }

    pub(in crate::kernel) fn has_consistent_root_schema(&self) -> bool {
        if self.is_rigid() {
            return true;
        }
        let root = &self.definition.root;
        self.schemas.definitions.get(root) == Some(&self.definition)
            && self.schemas.grounded.contains(root)
    }

    /// A one-declaration fixture. A test may deliberately construct an
    /// ungrounded datatype to exercise its rejection at elimination.
    #[cfg(any(test, feature = "test-support"))]
    pub fn test_definition(
        root: AlgebraicValueType,
        variants: Arc<[AlgebraicVariantType]>,
    ) -> Self {
        assert!(matches!(root, AlgebraicValueType::Application(_)));
        let schemas = Arc::new(AlgebraicSchemas::new(BTreeMap::from([(
            root.clone(),
            variants,
        )])));
        Self {
            definition: schemas.definitions[&root].clone(),
            schemas,
        }
    }

    /// Exercise intentionally inconsistent declarations.
    #[cfg(test)]
    pub(in crate::kernel) fn fixture(
        name: String,
        arguments: Vec<AlgebraicValueType>,
        variants: Arc<[AlgebraicVariantType]>,
        schemas: Arc<AlgebraicSchemas>,
    ) -> Self {
        Self {
            definition: Definition::intern(
                AlgebraicValueType::application(name, arguments),
                variants,
            ),
            schemas,
        }
    }

    #[cfg(test)]
    pub(in crate::kernel) fn with_test_variants(
        &self,
        variants: Arc<[AlgebraicVariantType]>,
    ) -> Self {
        Self {
            definition: Definition::intern(self.value_type(), variants),
            schemas: self.schemas.clone(),
        }
    }

    /// The object class the declaration of field `index` of constructor
    /// `variant` gives the object a pointer stored there designates. A type
    /// without classed fields answers without building its lookup key.
    pub(crate) fn field_object_class(
        &self,
        variant: &str,
        index: usize,
    ) -> Option<crate::kernel::effective_type::CAccessClass> {
        if self.is_rigid() || self.schemas.object_classes.is_empty() {
            return None;
        }
        self.schemas
            .object_classes
            .get(&self.definition.root)?
            .get(variant)?
            .get(index)?
            .clone()
    }

    /// A fresh symbolic value for field `index` of constructor `variant`,
    /// of kernel type `program_type`, carrying the class its declaration gives a
    /// pointer field's object.
    pub(crate) fn symbolic_program_field_value(
        &self,
        variant: &str,
        index: usize,
        program_type: ProgramType,
        variable: Variable,
    ) -> ProgramValue {
        let value = crate::kernel::symbolic_call_result(program_type, variable);
        match program_type
            .is_pointer()
            .then(|| self.field_object_class(variant, index))
            .flatten()
        {
            Some(class) => value.with_pointer_object_class(Some(class)),
            None => value,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct AlgebraicVariantType {
    pub name: String,
    pub fields: Vec<AlgebraicValueType>,
}

/// The finite nominal schema graph shared by every term of one resolved
/// algebraic type family. Groundedness is computed once when the graph is
/// formed so checking each constructor or variable does not rescan schemas
/// unrelated to that term.
///
/// The schemas also record, beside the field types, the object class a
/// pointer field's declaration gives the object it designates
/// (`design/effective-types.md`). A field's kernel type spells every struct
/// pointer as an `int32` pointer, so this is where a symbolic value of the
/// field gets the class a parameter of the declared type would have. Like a
/// pointer value's class it is not part of the type's identity: two types
/// that differ only in it are equal, and only fresh symbolic field values
/// read it.
#[derive(Debug, Eq, PartialEq)]
pub struct AlgebraicSchemas {
    definitions: BTreeMap<AlgebraicValueType, Interned<Definition>>,
    grounded: BTreeSet<AlgebraicValueType>,
    object_classes: BTreeMap<AlgebraicValueType, AlgebraicFieldObjectClasses>,
}

/// The declared object class of each field of each constructor of one
/// algebraic type, by constructor name; a field without one is `None`.
pub type AlgebraicFieldObjectClasses =
    BTreeMap<String, Arc<[Option<crate::kernel::effective_type::CAccessClass>]>>;

impl AlgebraicSchemas {
    pub fn new(variants: BTreeMap<AlgebraicValueType, Arc<[AlgebraicVariantType]>>) -> Self {
        let mut grounded = BTreeSet::new();
        loop {
            let before = grounded.len();
            for (value_type, constructors) in &variants {
                if constructors.iter().any(|constructor| {
                    constructor.fields.iter().all(|field| match field {
                        AlgebraicValueType::Program(_)
                        | AlgebraicValueType::ObjectPointer(_, _)
                        | AlgebraicValueType::Integer
                        | AlgebraicValueType::Parameter(_) => true,
                        AlgebraicValueType::Application(_) => grounded.contains(field),
                    })
                }) {
                    grounded.insert(value_type.clone());
                }
            }
            if grounded.len() == before {
                break;
            }
        }
        let definitions = variants
            .into_iter()
            .map(|(root, variants)| {
                let definition = Definition::intern(root.clone(), variants);
                (root, definition)
            })
            .collect();
        Self {
            definitions,
            grounded,
            object_classes: BTreeMap::new(),
        }
    }

    /// These schemas with the declared object classes of pointer fields.
    /// Entries for types or constructors without a classed field may be
    /// omitted.
    pub fn with_object_classes(
        mut self,
        object_classes: BTreeMap<AlgebraicValueType, AlgebraicFieldObjectClasses>,
    ) -> Self {
        self.object_classes = object_classes;
        self
    }

    pub fn get(&self, value_type: &AlgebraicValueType) -> Option<&Arc<[AlgebraicVariantType]>> {
        self.definitions.get(value_type).map(|d| &d.variants)
    }

    /// Select exactly the declaration of this application. Recursive fields
    /// refer back through the same graph without constructing a recursive type.
    pub fn resolve(self: &Arc<Self>, root: &AlgebraicValueType) -> Option<AlgebraicType> {
        crate::instrumentation::record_deterministic_work(1);
        if !matches!(root, AlgebraicValueType::Application(_)) || !self.grounded.contains(root) {
            return None;
        }
        Some(AlgebraicType {
            definition: self.definitions.get(root)?.clone(),
            schemas: self.clone(),
        })
    }

    #[cfg(test)]
    pub(crate) fn definitions(&self) -> BTreeMap<AlgebraicValueType, Arc<[AlgebraicVariantType]>> {
        self.definitions
            .iter()
            .map(|(key, d)| (key.clone(), d.variants.clone()))
            .collect()
    }
}
