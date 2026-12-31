//! A resolved datatype is its nominal application and the selected
//! constructor definition. The schema graph is evidence for elimination.
//! It stays with the handle, outside the logical identity: e.g. two
//! declarations can differ only in the class a pointer field carries.
use super::TypeApplication;
use super::intern::{Interned, Key, Pool};
use crate::kernel::{AlgebraicValueType, ProgramType, ProgramValue, Variable};
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{Hash, Hasher};
use std::sync::{Arc, LazyLock, Mutex};

#[derive(Clone)]
pub struct AlgebraicType {
    definition: Interned<Definition>,
    pub(in crate::kernel) schemas: AlgebraicSchemas,
}

#[derive(Eq, PartialEq, Ord, PartialOrd)]
struct Definition {
    root: AlgebraicValueType,
    variants: Arc<[AlgebraicVariantType]>,
    component: Option<Interned<Component>>,
    primitive: bool,
    // A permutation, derived once, preserves declaration order for display
    // and gives logarithmic lookup without copying names or field lists.
    by_name: Box<[usize]>,
}

impl Hash for Definition {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.root.hash(state);
        self.variants.hash(state);
        self.component.hash(state);
        self.primitive.hash(state);
    }
}

impl std::fmt::Debug for Definition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Definition")
            .field("root", &self.root)
            .field("variants", &self.variants)
            .finish()
    }
}

impl Key for Definition {
    fn pool() -> &'static Mutex<Pool<Self>> {
        static POOL: LazyLock<Mutex<Pool<Definition>>> = LazyLock::new(Mutex::default);
        &POOL
    }
}

impl Definition {
    fn intern(root: AlgebraicValueType, variants: Arc<[AlgebraicVariantType]>) -> Interned<Self> {
        Self::in_component(root, variants, None)
    }

    fn in_component(
        root: AlgebraicValueType,
        variants: Arc<[AlgebraicVariantType]>,
        component: Option<Interned<Component>>,
    ) -> Interned<Self> {
        for variant in variants.iter() {
            crate::instrumentation::record_deterministic_work(
                1 + variant.name.len() + variant.fields.len(),
            );
        }
        let mut by_name = if variants.len() > 1 {
            (0..variants.len()).collect::<Box<[_]>>()
        } else {
            Box::default()
        };
        by_name.sort_unstable_by(|&left, &right| {
            crate::instrumentation::record_deterministic_work(1);
            variants[left].name.cmp(&variants[right].name)
        });
        Interned::new(Self {
            by_name,
            root,
            variants,
            component,
            primitive: false,
        })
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
        (self.is_rigid(), &self.definition).cmp(&(other.is_rigid(), &other.definition))
    }
}

impl AlgebraicValueType {
    /// Opaque specification primitives are inhabited leaves. Their
    /// interpretation is independent of the enclosing declaration graph.
    pub(in crate::kernel) fn spec_primitive(&self) -> Option<AlgebraicType> {
        let Self::Application(app) = self else {
            return None;
        };
        if !app.arguments().is_empty() {
            return None;
        }
        AlgebraicType::spec_primitive_named(app.name())
    }
}

impl AlgebraicType {
    /// Opaque, inhabited Click values that can also be fields of a model.
    pub(super) fn spec_primitive_named(name: &str) -> Option<Self> {
        match name {
            "type" => Some(Self::type_value()),
            "any" => Some(Self::any()),
            "Representation" => Some(Self::representation()),
            _ => None,
        }
    }

    pub(in crate::kernel) fn representation() -> Self {
        static REPRESENTATION: LazyLock<AlgebraicType> = LazyLock::new(|| {
            AlgebraicType::primitive(TypeApplication::new("Representation".into(), vec![]))
        });
        REPRESENTATION.clone()
    }

    pub fn any() -> Self {
        static ANY: LazyLock<AlgebraicType> =
            LazyLock::new(|| AlgebraicType::primitive(TypeApplication::new("any".into(), vec![])));
        ANY.clone()
    }

    pub fn type_value() -> Self {
        static TYPE: LazyLock<AlgebraicType> =
            LazyLock::new(|| AlgebraicType::primitive(TypeApplication::new("type".into(), vec![])));
        TYPE.clone()
    }

    /// A monomorphic declaration from a program frontend. The only
    /// recursive reference it can introduce is to itself. An external
    /// application is selected through a supplied, already resolved type.
    pub fn with_imports(
        name: String,
        arguments: Vec<AlgebraicValueType>,
        variants: Arc<[AlgebraicVariantType]>,
        imports: impl IntoIterator<Item = Self>,
    ) -> Result<Self, String> {
        let mut available = BTreeMap::new();
        for import in imports {
            crate::instrumentation::record_deterministic_work(1);
            if import.is_parameter() {
                return Err(format!(
                    "cannot import a type parameter as a datatype in `{name}`"
                ));
            }
            if let Some(other) = available.insert(import.value_type(), import.schemas.clone())
                && other != import.schemas
            {
                return Err(format!(
                    "conflicting definitions of `{}` in `{name}`",
                    import.name()
                ));
            }
        }
        let root = AlgebraicValueType::application(name.clone(), arguments);
        if available.contains_key(&root) {
            return Err(format!(
                "the definition of `{name}` shadows an imported type"
            ));
        }
        let mut imports = BTreeMap::new();
        let mut names = BTreeSet::new();
        let mut grounded = false;
        for variant in variants.iter() {
            if !names.insert(variant.name.as_str()) {
                return Err(format!(
                    "algebraic datatype `{name}` repeats variant `{}`",
                    variant.name
                ));
            }
            let mut recursive = false;
            for field in &variant.fields {
                crate::instrumentation::record_deterministic_work(1);
                match field {
                    AlgebraicValueType::Application(_) if field == &root => recursive = true,
                    AlgebraicValueType::Application(_) if field.spec_primitive().is_some() => {}
                    AlgebraicValueType::Application(app) => {
                        let schema = available.get(field).ok_or_else(|| {
                            format!("missing declaration of `{}` in `{name}`", app.name())
                        })?;
                        imports.insert(field.clone(), schema.clone());
                    }
                    AlgebraicValueType::Program(ty) if !ty.is_model_value() => {
                        return Err(format!(
                            "variant `{name}::{}` cannot store a field of type {ty:?}",
                            variant.name
                        ));
                    }
                    AlgebraicValueType::ObjectPointer(ty, _) if !ty.is_object_pointer() => {
                        return Err(format!("invalid pointer field in `{name}`"));
                    }
                    _ => {}
                }
            }
            grounded |= !recursive;
        }
        if !grounded {
            return Err(format!(
                "recursive algebraic datatype `{name}` has no finite constructor value"
            ));
        }
        let schema =
            AlgebraicSchemas::group(vec![(root.clone(), variants)], imports, BTreeMap::new());
        Ok(Self {
            definition: schema.0.definitions[&root].clone(),
            schemas: schema,
        })
    }

    /// A self-contained declaration, such as a tuple of program values.
    pub fn single(
        name: String,
        arguments: Vec<AlgebraicValueType>,
        variants: Arc<[AlgebraicVariantType]>,
    ) -> Option<Self> {
        Self::with_imports(name, arguments, variants, []).ok()
    }

    pub fn parameter(name: String) -> Self {
        Self {
            definition: Definition::intern(AlgebraicValueType::Parameter(name), Arc::from([])),
            schemas: AlgebraicSchemas::empty(),
        }
    }

    /// A primitive is opaque. Only program primitives have storage.
    /// Its typed arguments are retained even though it has no constructors.
    pub fn primitive(application: TypeApplication) -> Self {
        let definition = Interned::new(Definition {
            root: AlgebraicValueType::Application(application),
            variants: Arc::from([]),
            component: None,
            primitive: true,
            by_name: Box::default(),
        });
        // An opaque argument is an inhabited leaf. A containing datatype
        // can select its exact definition, but cannot eliminate it.
        let schemas = AlgebraicSchemas(Interned::new(SchemaGraph {
            definitions: BTreeMap::from([(definition.root.clone(), definition.clone())]),
            imports: BTreeMap::new(),
            object_classes: BTreeMap::new(),
        }));
        Self {
            definition,
            schemas,
        }
    }

    pub fn primitive_instance(&self) -> Option<&TypeApplication> {
        if !self.definition.primitive {
            return None;
        }
        let AlgebraicValueType::Application(app) = &self.definition.root else {
            unreachable!("a primitive has a nominal application")
        };
        Some(app)
    }

    pub fn application(&self) -> Option<&TypeApplication> {
        match &self.definition.root {
            AlgebraicValueType::Application(app) => Some(app),
            _ => None,
        }
    }

    pub fn is_parameter(&self) -> bool {
        matches!(self.definition.root, AlgebraicValueType::Parameter(_))
    }

    /// A rigid type has no constructor or induction rules.
    pub fn is_rigid(&self) -> bool {
        self.is_parameter() || self.definition.primitive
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

    fn variant_index(&self, name: &str) -> Option<usize> {
        crate::instrumentation::record_deterministic_work(1);
        let index = &self.definition.by_name;
        if index.is_empty() {
            return (self.variants().first()?.name == name).then_some(0);
        }
        let position = index
            .binary_search_by(|&i| {
                crate::instrumentation::record_deterministic_work(1);
                self.variants()[i].name.as_str().cmp(name)
            })
            .ok()?;
        Some(index[position])
    }

    /// Select a constructor in this declaration without scanning its siblings.
    pub fn variant(&self, name: &str) -> Option<&AlgebraicVariantType> {
        Some(&self.variants()[self.variant_index(name)?])
    }

    /// The declared program carrier of a selected field, including a
    /// pointer's concrete pointee. This lookup does not inspect a value
    /// or determine which variant is active.
    pub fn program_field_type(&self, variant: &str, index: usize) -> Option<ProgramType> {
        match self.variant(variant)?.fields.get(index)? {
            AlgebraicValueType::Program(ty) | AlgebraicValueType::ObjectPointer(ty, _) => Some(*ty),
            _ => None,
        }
    }

    /// Require a nonempty, exhaustive match. Select field declarations
    /// once in the written arm order. No match can eliminate a rigid name
    /// or inspect an opaque primitive, even with an empty list of arms.
    pub(in crate::kernel) fn match_variants<'d, 'a, A>(
        &'d self,
        arms: &'a [A],
        select: impl Fn(&A) -> &str,
        accepts: impl Fn(&A, &AlgebraicVariantType) -> bool,
    ) -> Option<Vec<(&'a A, &'d AlgebraicVariantType)>> {
        if arms.is_empty() || arms.len() != self.variants().len() || self.is_rigid() {
            return None;
        }
        let mut seen = vec![false; arms.len()];
        arms.iter()
            .map(|arm| {
                let i = self.variant_index(select(arm))?;
                let variant = &self.variants()[i];
                crate::instrumentation::record_deterministic_work(1 + variant.fields.len());
                if std::mem::replace(&mut seen[i], true) || !accepts(arm, variant) {
                    return None;
                }
                Some((arm, variant))
            })
            .collect()
    }

    pub fn shared_variants(&self) -> Arc<[AlgebraicVariantType]> {
        self.definition.variants.clone()
    }

    pub fn value_type(&self) -> AlgebraicValueType {
        self.definition.root.clone()
    }

    /// Resolve a field in this declaration's own schema, including all
    /// arguments of a nested datatype with the same constructor name.
    pub fn resolve_nested_type(&self, value_type: &AlgebraicValueType) -> Option<Self> {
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
        self.schemas.selects(root, self)
    }

    /// A one-declaration fixture. A test may deliberately construct an
    /// ungrounded datatype to exercise its rejection at elimination.
    #[cfg(any(test, feature = "test-support"))]
    pub fn test_definition(
        root: AlgebraicValueType,
        variants: Arc<[AlgebraicVariantType]>,
    ) -> Self {
        assert!(matches!(root, AlgebraicValueType::Application(_)));
        let schemas = AlgebraicSchemas::new(BTreeMap::from([(root.clone(), variants.clone())]));
        schemas.resolve(&root).unwrap_or_else(|| Self {
            definition: Definition::intern(root, variants),
            schemas,
        })
    }

    /// Exercise intentionally inconsistent declarations.
    #[cfg(test)]
    pub(in crate::kernel) fn fixture(
        name: String,
        arguments: Vec<AlgebraicValueType>,
        variants: Arc<[AlgebraicVariantType]>,
        schemas: AlgebraicSchemas,
    ) -> Self {
        let root = AlgebraicValueType::application(name, arguments);
        if let Some(resolved) = schemas.resolve(&root)
            && resolved.variants() == variants.as_ref()
        {
            return resolved;
        }
        Self {
            definition: Definition::intern(root, variants),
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
        if self.is_rigid() || self.schemas.0.object_classes.is_empty() {
            return None;
        }
        self.schemas
            .0
            .object_classes
            .get(&self.definition.root)?
            .get(variant)?
            .get(index)?
            .clone()
    }

    /// Select the carrier and the original object evidence together. A
    /// declared class on an ordinary program field takes precedence over
    /// the requirement supplied by a model field.
    pub(crate) fn symbolic_program_field_value(
        &self,
        variant: &AlgebraicVariantType,
        index: usize,
        variable: Variable,
    ) -> Option<ProgramValue> {
        let field = variant.fields.get(index)?;
        let (AlgebraicValueType::Program(ty) | AlgebraicValueType::ObjectPointer(ty, _)) = field
        else {
            return None;
        };
        let value = ty.symbolic_binding(variable)?;
        let class = if ty.is_object_pointer() {
            self.field_object_class(&variant.name, index)
                .or_else(|| field.object_class())
        } else {
            None
        };
        Some(value.with_pointer_object_class(class))
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct AlgebraicVariantType {
    pub name: String,
    pub fields: Vec<AlgebraicValueType>,
}

/// All constructor evidence reachable during elimination. Interning this
/// separate key lets two terms share storage only when they retain the
/// same declarations and field classes. A read never walks the graph.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct AlgebraicSchemas(Interned<SchemaGraph>);

#[derive(Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
struct SchemaGraph {
    definitions: BTreeMap<AlgebraicValueType, Interned<Definition>>,
    imports: BTreeMap<AlgebraicValueType, AlgebraicSchemas>,
    object_classes: BTreeMap<AlgebraicValueType, AlgebraicFieldObjectClasses>,
}

impl Key for SchemaGraph {
    fn pool() -> &'static Mutex<Pool<Self>> {
        static POOL: LazyLock<Mutex<Pool<SchemaGraph>>> = LazyLock::new(Mutex::default);
        &POOL
    }
}

/// A mutually recursive group has one finite key. References within it
/// are nominal. References leaving it select already interned declarations
/// in nominal order. This distinguishes two Wrapper(Child) declarations when
/// Child differs, without tying a child to whichever parent reached it.
#[derive(Eq, PartialEq, Hash, Ord, PartialOrd)]
struct Component {
    members: Vec<(AlgebraicValueType, Arc<[AlgebraicVariantType]>)>,
    children: Vec<Interned<Definition>>,
}

impl Key for Component {
    fn pool() -> &'static Mutex<Pool<Self>> {
        static POOL: LazyLock<Mutex<Pool<Component>>> = LazyLock::new(Mutex::default);
        &POOL
    }
}

/// The declared object class of each field of each constructor of one
/// algebraic type, by constructor name. A field without one is `None`.
pub(super) type AlgebraicFieldObjectClasses =
    BTreeMap<String, Arc<[Option<crate::kernel::effective_type::CAccessClass>]>>;

impl AlgebraicSchemas {
    fn empty() -> Self {
        static EMPTY: LazyLock<AlgebraicSchemas> =
            LazyLock::new(|| AlgebraicSchemas::group(vec![], BTreeMap::new(), BTreeMap::new()));
        EMPTY.clone()
    }

    /// Only the definitions of one recursive component live here.
    /// Imported fields point to their own scopes. No unrelated sibling
    /// or enclosing declaration can affect a field's identity or evidence.
    fn group(
        members: Vec<(AlgebraicValueType, Arc<[AlgebraicVariantType]>)>,
        imports: BTreeMap<AlgebraicValueType, Self>,
        object_classes: BTreeMap<AlgebraicValueType, AlgebraicFieldObjectClasses>,
    ) -> Self {
        let component = (members.len() > 1 || !imports.is_empty()).then(|| {
            let children = imports
                .iter()
                .map(|(root, scope)| scope.0.definitions[root].clone())
                .collect();
            Interned::new(Component {
                members: members.clone(),
                children,
            })
        });
        let definitions = members
            .into_iter()
            .map(|(root, variants)| {
                let d = Definition::in_component(root.clone(), variants, component.clone());
                (root, d)
            })
            .collect();
        Self(Interned::new(SchemaGraph {
            definitions,
            imports,
            object_classes,
        }))
    }

    /// Compile the concrete reference graph. Substitution can expose a
    /// new cycle: A = Box<A>, Box<T> = T has no finite value, even though
    /// each declaration alone has an apparently grounded constructor.
    pub(super) fn instantiate(
        variants: BTreeMap<AlgebraicValueType, Arc<[AlgebraicVariantType]>>,
        mut object_classes: BTreeMap<AlgebraicValueType, AlgebraicFieldObjectClasses>,
        primitives: BTreeMap<AlgebraicValueType, Self>,
    ) -> BTreeMap<AlgebraicValueType, Self> {
        // Map order supplies stable local positions. No index escapes into
        // type identity. A missing definition makes the component unusable.
        let rows: Vec<_> = variants.into_iter().collect();
        let index: std::collections::HashMap<_, _> = rows
            .iter()
            .enumerate()
            .map(|(i, (name, _))| (name, i))
            .collect();
        let mut edges = vec![vec![]; rows.len()];
        let mut finite = super::ground::FiniteConstructors::new(rows.len());
        let mut complete = vec![true; rows.len()];
        let mut leaves = BTreeMap::<usize, BTreeMap<_, _>>::new();
        for (i, (_, variants)) in rows.iter().enumerate() {
            for variant in variants.iter() {
                let start = edges[i].len();
                for field in &variant.fields {
                    if let AlgebraicValueType::Application(_) = field
                        && field.spec_primitive().is_none()
                    {
                        match index.get(field) {
                            Some(&j) => edges[i].push(j),
                            None if let Some(leaf) = primitives.get(field) => {
                                leaves
                                    .entry(i)
                                    .or_default()
                                    .insert(field.clone(), leaf.clone());
                            }
                            None => complete[i] = false,
                        }
                    }
                }
                finite.constructor(i, edges[i][start..].iter().copied());
            }
        }
        let grounded = finite.finish();
        let mut groups =
            crate::kernel::owned_footprint_reach::strongly_connected_components(&edges);
        let mut group_of = vec![0; rows.len()];
        for (id, group) in groups.iter_mut().enumerate() {
            group.sort_unstable();
            for &i in group.iter() {
                group_of[i] = id;
            }
        }
        let mut resolved: Vec<Option<Self>> = vec![None; rows.len()];
        // Kosaraju emits source components first. Build the leaves first.
        'groups: for (id, group) in groups.into_iter().enumerate().rev() {
            let mut imports = BTreeMap::new();
            let mut classes = BTreeMap::new();
            for &i in &group {
                if !complete[i] || !grounded[i] {
                    continue 'groups;
                }
                if let Some(selected) = leaves.remove(&i) {
                    imports.extend(selected);
                }
                for &j in &edges[i] {
                    if group_of[j] != id {
                        let Some(child) = &resolved[j] else {
                            continue 'groups;
                        };
                        imports.insert(rows[j].0.clone(), child.clone());
                    }
                }
                let (name, _) = &rows[i];
                if let Some(fields) = object_classes.remove(name) {
                    classes.insert(name.clone(), fields);
                }
            }
            let members = group.iter().map(|&i| rows[i].clone()).collect();
            let scope = Self::group(members, imports, classes);
            for i in group {
                resolved[i] = Some(scope.clone());
            }
        }
        rows.into_iter()
            .zip(resolved)
            .filter_map(|((root, _), scope)| Some((root, scope?)))
            .collect()
    }

    /// Fixtures can request several roots, including invalid declarations.
    #[cfg(any(test, feature = "test-support"))]
    pub fn new(variants: BTreeMap<AlgebraicValueType, Arc<[AlgebraicVariantType]>>) -> Self {
        let mut scopes = Self::instantiate(variants, BTreeMap::new(), BTreeMap::new());
        if scopes.len() == 1 {
            return scopes.pop_first().unwrap().1;
        }
        Self(Interned::new(SchemaGraph {
            definitions: BTreeMap::new(),
            imports: scopes,
            object_classes: BTreeMap::new(),
        }))
    }

    pub(in crate::kernel) fn selects(
        &self,
        value_type: &AlgebraicValueType,
        ty: &AlgebraicType,
    ) -> bool {
        if let Some(primitive) = value_type.spec_primitive() {
            return *ty == primitive;
        }
        let scope = self.0.imports.get(value_type).unwrap_or(self);
        scope.0.definitions.get(value_type) == Some(&ty.definition)
    }

    pub fn resolve(&self, root: &AlgebraicValueType) -> Option<AlgebraicType> {
        crate::instrumentation::record_deterministic_work(1);
        if let Some(primitive) = root.spec_primitive() {
            return Some(primitive);
        }
        let scope = self.0.imports.get(root).unwrap_or(self);
        Some(AlgebraicType {
            definition: scope.0.definitions.get(root)?.clone(),
            schemas: scope.clone(),
        })
    }

    #[cfg(test)]
    pub(crate) fn definitions(&self) -> BTreeMap<AlgebraicValueType, Arc<[AlgebraicVariantType]>> {
        self.0
            .definitions
            .iter()
            .map(|(key, d)| (key.clone(), d.variants.clone()))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::TypeParameterName;
    use AlgebraicValueType as Field;

    fn nominal(name: &str) -> Field {
        Field::application(name.into(), vec![])
    }

    fn variant(name: &str, fields: Vec<Field>) -> AlgebraicVariantType {
        AlgebraicVariantType {
            name: name.into(),
            fields,
        }
    }

    #[test]
    fn nested_definitions_follow_only_reachable_declarations() {
        let graph = |leaf, extra| {
            let mut entries = BTreeMap::from([
                (
                    nominal("Wrapper"),
                    Arc::from([variant("C", vec![nominal("Left")])]),
                ),
                (
                    nominal("Left"),
                    Arc::from([variant("L", vec![nominal("Right")])]),
                ),
                (
                    nominal("Right"),
                    Arc::from([
                        variant("R", vec![nominal("Left")]),
                        variant("Leaf", vec![Field::Program(leaf)]),
                    ]),
                ),
            ]);
            if extra {
                entries.insert(nominal("Unrelated"), Arc::from([variant("D", vec![])]));
            }
            AlgebraicSchemas::new(entries)
        };
        let first = graph(ProgramType::Int32, false);
        let same = graph(ProgramType::Int32, true);
        let changed = graph(ProgramType::UInt32, false);
        assert_ne!(first, same);
        for root in ["Wrapper", "Left", "Right"] {
            let name = nominal(root);
            let a = first.resolve(&name).unwrap();
            let b = same.resolve(&name).unwrap();
            let c = changed.resolve(&name).unwrap();
            assert_eq!(a, b);
            assert_ne!(a, c);
            assert_ne!(a.cmp(&c), std::cmp::Ordering::Equal);
            assert!(!first.selects(&name, &c));
            assert_eq!(TypeParameterName::of(&a), TypeParameterName::of(&b));
            assert_ne!(TypeParameterName::of(&a), TypeParameterName::of(&c));
        }
    }

    #[test]
    fn program_imports_retain_their_selected_nested_scope() {
        let leaf = |ty| {
            AlgebraicType::single(
                "Leaf".into(),
                vec![],
                Arc::from([variant("One", vec![Field::Program(ty)])]),
            )
            .unwrap()
        };
        let wrap = |name: &str, inner: &AlgebraicType| {
            AlgebraicType::with_imports(
                name.into(),
                vec![],
                Arc::from([variant("Only", vec![inner.value_type()])]),
                [inner.clone()],
            )
            .unwrap()
        };
        let a = leaf(ProgramType::UInt8);
        let b = leaf(ProgramType::Int32);
        let wrapper = wrap("Wrapper", &a);
        let outer = wrap("Outer", &wrapper);
        let inner = outer.resolve_nested_type(&wrapper.value_type()).unwrap();
        assert_eq!(inner.resolve_nested_type(&a.value_type()).unwrap(), a);
        assert!(
            AlgebraicType::with_imports(
                "Conflict".into(),
                vec![],
                Arc::from([variant("Wrap", vec![a.value_type()])]),
                [a, b],
            )
            .unwrap_err()
            .contains("conflicting definitions")
        );
    }

    #[test]
    fn a_program_carrier_retains_the_selected_field_evidence() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let new = |class| {
            let name = nominal("Evidence");
            let variants = Arc::from([variant(
                "Wrap",
                vec![Field::Program(ProgramType::Int64.ptr())],
            )]);
            let fields = BTreeMap::from([(
                "Wrap".to_string(),
                Arc::from([Some(CAccessClass::Scalar(class))]),
            )]);
            let graph = AlgebraicSchemas::instantiate(
                BTreeMap::from([(name.clone(), variants)]),
                BTreeMap::from([(name.clone(), fields)]),
                BTreeMap::new(),
            );
            graph[&name].resolve(&name).unwrap()
        };
        let a = new(CScalarClass::Long);
        let b = new(CScalarClass::LongLong);
        assert_eq!(a, b);
        let signature = |ty| {
            crate::kernel::PureFunctionSignature::new(
                "select".into(),
                vec![],
                crate::kernel::KernelType::Algebraic(ty),
            )
            .unwrap()
        };
        let first = signature(a.clone());
        let second = signature(b.clone());
        assert_ne!(first, second);
        assert_eq!(first, signature(a.clone()));
        let left = TypeParameterName::of(&a);
        let right = TypeParameterName::of(&b);
        assert_ne!(left, right);
        assert_ne!(left.cmp(&right), std::cmp::Ordering::Equal);
        assert_eq!(
            left.algebraic_type().field_object_class("Wrap", 0),
            Some(CAccessClass::Scalar(CScalarClass::Long))
        );
        assert_eq!(
            right.algebraic_type().field_object_class("Wrap", 0),
            Some(CAccessClass::Scalar(CScalarClass::LongLong))
        );
    }

    #[test]
    fn unusable_fields_cannot_hide_behind_a_finite_alternative() {
        let invalid = [
            variant("Repeat", vec![]),
            variant("Missing", vec![nominal("Undefined")]),
            variant("NoValue", vec![Field::Program(ProgramType::Void)]),
            variant(
                "WrongClass",
                vec![Field::ObjectPointer(
                    ProgramType::Int32,
                    crate::kernel::effective_type::CAccessClass::VOID_POINTER,
                )],
            ),
        ];
        for other in invalid {
            assert!(
                AlgebraicType::single(
                    "A".into(),
                    vec![],
                    Arc::from([variant("Repeat", vec![]), other])
                )
                .is_none()
            );
        }
        let ungrounded = AlgebraicSchemas::new(BTreeMap::from([
            (nominal("A"), Arc::from([variant("A", vec![nominal("B")])])),
            (nominal("B"), Arc::from([variant("B", vec![nominal("A")])])),
            (nominal("OK"), Arc::from([variant("Value", vec![])])),
        ]));
        assert!(ungrounded.resolve(&nominal("A")).is_none());
        assert!(ungrounded.resolve(&nominal("B")).is_none());
        assert!(ungrounded.resolve(&nominal("OK")).is_some());
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/types/datatype.rs");
}
