//! Checked datatype declarations and capture-free instantiation.
//! A frontend lends its fields to the declaration compiler. The compiler
//! resolves names once into a topologically ordered table of type operations
//! per declaration. Slots are local to that declaration, including inside
//! references to other datatypes. Applications keep their nominal identity.
use super::{
    AlgebraicFieldObjectClasses, AlgebraicSchemas, AlgebraicType, AlgebraicVariantType,
    ProgramType, TypeApplication, TypeParameterName, ground::FiniteConstructors,
};
use crate::instrumentation::{MemoCharge, record_deterministic_work};
use crate::kernel::{AlgebraicValueType as Value, effective_type::CAccessClass};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

/// Borrowed input. Only a record describes the fields of program storage.
/// A model can be generic and a primitive has no constructors.
pub struct DatatypeDeclaration<'a, F> {
    name: &'a str,
    parameters: &'a [String],
    variants: Vec<(&'a str, &'a [F])>,
    kind: DeclarationKind,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum DeclarationKind {
    Model,
    Record,
    Primitive,
}

impl DeclarationKind {
    fn admits_program_field(self, ty: ProgramType) -> bool {
        match self {
            // A record can describe a callback slot or an inline array.
            // Neither becomes a first-class model value by being stored.
            Self::Record => ty != ProgramType::Void,
            Self::Model => ty.is_model_value(),
            Self::Primitive => false,
        }
    }
}

impl<'a, F> DatatypeDeclaration<'a, F> {
    pub fn model(
        name: &'a str,
        parameters: &'a [String],
        variants: Vec<(&'a str, &'a [F])>,
    ) -> Self {
        Self {
            name,
            parameters,
            variants,
            kind: DeclarationKind::Model,
        }
    }

    /// A concrete program struct has one constructor in field order.
    pub fn record(name: &'a str, fields: &'a [F]) -> Self {
        Self {
            name,
            parameters: &[],
            variants: vec![(name, fields)],
            kind: DeclarationKind::Record,
        }
    }

    pub fn primitive(name: &'a str, parameters: &'a [String]) -> Self {
        Self {
            name,
            parameters,
            variants: Vec::new(),
            kind: DeclarationKind::Primitive,
        }
    }
}

/// The parts of a written field needed during declaration formation.
/// The required class participates in logical identity. The declared
/// class supplies evidence when introducing a fresh symbolic field.
pub enum FieldForm<'a, F> {
    Parameter(&'a str),
    Integer,
    Program {
        ty: ProgramType,
        required: Option<CAccessClass>,
        declared: Option<CAccessClass>,
    },
    Application(&'a str, &'a [F]),
}

pub trait DatatypeField: Sized {
    fn form(&self) -> FieldForm<'_, Self>;
}

mod packability;

pub struct DatatypeDeclarations {
    declarations: BTreeMap<String, Declaration>,
    // A closed enumeration has no fields to substitute. Its constructor
    // index belongs to the declaration, even on a function's first use.
    enumerations: BTreeMap<String, AlgebraicType>,
    // Only a lookup key for this particular compiled environment. It never
    // enters type identity, structural equality, printing or proof order.
    scope: u64,
}

impl PartialEq for DatatypeDeclarations {
    fn eq(&self, other: &Self) -> bool {
        self.declarations == other.declarations
    }
}
impl Eq for DatatypeDeclarations {}

impl std::fmt::Debug for DatatypeDeclarations {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DatatypeDeclarations")
            .field("declarations", &self.declarations)
            .finish()
    }
}

// The weak pools share *finished* types, but looking one up there already
// requires computing its fields. Resolve a selected application once per
// scope instead. A later function pays for its first use independently.
type Instances = HashMap<(u64, TypeApplication), (AlgebraicType, Rc<MemoCharge>)>;
thread_local! {
    static INSTANCES: std::cell::RefCell<Instances> = Default::default();
}

pub(in crate::kernel) fn clear_instances() {
    INSTANCES.with(|memo| memo.borrow_mut().clear());
}

#[derive(Debug, Eq, PartialEq)]
struct Declaration {
    parameters: Vec<String>,
    // Only the parameters reachable through stored fields constrain a pack.
    // None denotes an ineligible declaration, even without parameters.
    packable: Option<Vec<usize>>,
    nodes: Vec<Operation>,
    variants: Option<Vec<Constructor>>,
    classes: AlgebraicFieldObjectClasses,
}

#[derive(Debug, Eq, PartialEq)]
struct Constructor {
    name: String,
    fields: Vec<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum Operation {
    Fixed(Value),
    Argument(usize),
    /// Substitute the parameter under the whole declared type. No level of
    /// indirection, slice element or array bound is implicit in this slot.
    Declarator {
        parameter: usize,
        ty: ProgramType,
    },
    Apply {
        name: String,
        children: Vec<usize>,
        // Reuse a closed application during substitution. Its dependencies
        // still determine whether a value containing it can be packed.
        fixed: Option<Value>,
    },
}

struct Header {
    id: usize,
    arity: usize,
    kind: DeclarationKind,
}

struct Compiler<'a> {
    owner: &'a str,
    kind: DeclarationKind,
    headers: &'a BTreeMap<&'a str, Header>,
    parameters: BTreeMap<&'a str, usize>,
    slots: HashMap<Operation, usize>,
    nodes: Vec<Operation>,
    edges: Vec<usize>,
    changed_arguments: Vec<(usize, &'a str)>,
}

impl<'a> Compiler<'a> {
    fn parameter(&self, name: &str, variant: &str) -> Result<usize, String> {
        self.parameters.get(name).copied().ok_or_else(|| {
            format!(
                "variant `{}::{variant}` uses unknown type parameter `{name}`",
                self.owner
            )
        })
    }

    fn field<F: DatatypeField>(
        &mut self,
        variant: &'a str,
        field: &F,
    ) -> Result<(usize, Option<CAccessClass>), String> {
        record_deterministic_work(1);
        let mut class = None;
        let operation = match field.form() {
            FieldForm::Integer if self.kind == DeclarationKind::Record => {
                return Err(format!(
                    "record `{}` cannot store a mathematical integer",
                    self.owner
                ));
            }
            FieldForm::Integer => Operation::Fixed(Value::Integer),
            FieldForm::Program {
                ty,
                required,
                declared,
            } => {
                if (required.is_some() || declared.is_some()) && !ty.is_object_pointer() {
                    return Err(format!(
                        "variant `{}::{variant}` declares an object class on a non-pointer field",
                        self.owner
                    ));
                }
                if !self.kind.admits_program_field(ty) {
                    return Err(format!(
                        "variant `{}::{variant}` cannot store a field of type {ty:?}",
                        self.owner
                    ));
                }
                class = declared;
                if self.kind == DeclarationKind::Model
                    && let Some(name) = ty.element_parameter()
                    && name.algebraic_type().is_parameter()
                {
                    Operation::Declarator {
                        parameter: self.parameter(name.name(), variant)?,
                        ty,
                    }
                } else {
                    Operation::Fixed(match required {
                        Some(required) => Value::ObjectPointer(ty, required),
                        None => Value::Program(ty),
                    })
                }
            }
            FieldForm::Parameter(name) => Operation::Argument(self.parameter(name, variant)?),
            FieldForm::Application(name, arguments) => {
                let owner = self.owner;
                let Some(&Header { id, arity, kind }) = self.headers.get(name) else {
                    return Err(format!(
                        "variant `{owner}::{variant}` uses unknown algebraic datatype `{name}`"
                    ));
                };
                if self.kind == DeclarationKind::Record && kind != DeclarationKind::Record {
                    return Err(format!("record `{owner}` cannot embed model type `{name}`"));
                }
                if arity != arguments.len() {
                    return Err(format!(
                        "algebraic datatype `{name}` expects {arity} type argument(s), got {} in variant `{owner}::{variant}`",
                        arguments.len()
                    ));
                }
                self.edges.push(id);
                let children = arguments
                    .iter()
                    .map(|argument| self.field(variant, argument).map(|(slot, _)| slot))
                    .collect::<Result<Vec<_>, _>>()?;
                if children.len() != self.parameters.len()
                    || !children
                        .iter()
                        .enumerate()
                        .all(|(i, &slot)| self.nodes[slot] == Operation::Argument(i))
                {
                    self.changed_arguments.push((id, variant));
                }
                // An application without a free slot can be shared unchanged
                // by every instance of the declaration.
                let fixed = children
                    .iter()
                    .map(|&i| match &self.nodes[i] {
                        Operation::Fixed(ty)
                        | Operation::Apply {
                            fixed: Some(ty), ..
                        } => Some(ty.clone()),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()
                    .map(|args| Value::application(name.to_owned(), args));
                Operation::Apply {
                    name: name.to_owned(),
                    children,
                    fixed,
                }
            }
        };
        let slot = *self.slots.entry(operation.clone()).or_insert_with(|| {
            let i = self.nodes.len();
            self.nodes.push(operation);
            i
        });
        Ok((slot, class))
    }
}

impl DatatypeDeclarations {
    /// Resolve each written occurrence once, checking recursion on the
    /// declaration graph before any concrete instantiation can take place.
    pub fn new<'a, F: DatatypeField + 'a>(
        input: Vec<DatatypeDeclaration<'a, F>>,
    ) -> Result<Self, String> {
        let mut headers = BTreeMap::new();
        for (id, source) in input.iter().enumerate() {
            let name = source.name;
            let header = Header {
                id,
                arity: source.parameters.len(),
                kind: source.kind,
            };
            if headers.insert(name, header).is_some() {
                return Err(format!("duplicate algebraic datatype definition `{name}`"));
            }
            if source.kind == DeclarationKind::Model && source.variants.is_empty() {
                return Err(format!(
                    "algebraic datatype `{name}` must declare at least one variant"
                ));
            }
        }
        let mut declarations = BTreeMap::new();
        let mut finite = FiniteConstructors::new(input.len());
        let mut dependencies = vec![];
        let mut changed = vec![];
        for (id, source) in input.into_iter().enumerate() {
            let owner = source.name;
            let mut parameters = BTreeMap::new();
            for (index, parameter) in source.parameters.iter().enumerate() {
                if parameters.insert(parameter.as_str(), index).is_some() {
                    return Err(format!(
                        "algebraic datatype `{owner}` repeats type parameter `{parameter}`"
                    ));
                }
            }
            let mut compiler = Compiler {
                owner,
                kind: source.kind,
                headers: &headers,
                parameters,
                slots: HashMap::new(),
                nodes: vec![],
                edges: vec![],
                changed_arguments: vec![],
            };
            let mut classes = BTreeMap::new();
            let variants = if source.kind != DeclarationKind::Primitive {
                let mut names = BTreeSet::new();
                let mut constructors = vec![];
                for (name, fields) in source.variants {
                    if !names.insert(name) {
                        return Err(format!(
                            "algebraic datatype `{owner}` repeats variant `{name}`"
                        ));
                    }
                    let mut direct = vec![];
                    let mut slots = Vec::with_capacity(fields.len());
                    let mut evidence = Vec::with_capacity(fields.len());
                    for field in fields {
                        let start = compiler.edges.len();
                        let (slot, class) = compiler.field(name, field)?;
                        // An application emits the direct edge before its arguments.
                        if let Some(&target) = compiler.edges.get(start) {
                            direct.push(target);
                        }
                        slots.push(slot);
                        evidence.push(class);
                    }
                    finite.constructor(id, direct);
                    if evidence.iter().any(Option::is_some) {
                        classes.insert(name.to_owned(), Arc::from(evidence));
                    }
                    constructors.push(Constructor {
                        name: name.to_owned(),
                        fields: slots,
                    });
                }
                Some(constructors)
            } else {
                finite.constructor(id, []);
                None
            };
            dependencies.push(compiler.edges);
            changed.push(compiler.changed_arguments);
            declarations.insert(
                owner.to_owned(),
                Declaration {
                    parameters: source.parameters.to_vec(),
                    packable: match source.kind {
                        DeclarationKind::Model => Some(Vec::new()),
                        DeclarationKind::Primitive
                            if AlgebraicType::spec_primitive_named(owner).is_some() =>
                        {
                            Some(Vec::new())
                        }
                        _ => None,
                    },
                    nodes: compiler.nodes,
                    variants,
                    classes,
                },
            );
        }
        let groups =
            crate::kernel::owned_footprint_reach::strongly_connected_components(&dependencies);
        let mut component = vec![0; headers.len()];
        for (index, group) in groups.into_iter().enumerate() {
            for owner in group {
                component[owner] = index;
            }
        }
        for (&name, header) in &headers {
            for &(target, variant) in &changed[header.id] {
                if component[header.id] == component[target] {
                    return Err(format!(
                        "recursive algebraic datatype occurrence in variant `{name}::{variant}` must preserve type parameters exactly"
                    ));
                }
            }
        }
        let grounded = finite.finish();
        if let Some((name, _)) = headers.iter().find(|(_, header)| !grounded[header.id]) {
            return Err(format!(
                "recursive algebraic datatype `{name}` has no finite constructor value"
            ));
        }
        packability::summarize(&mut declarations);
        static NEXT_SCOPE: AtomicU64 = AtomicU64::new(1);
        let scope = NEXT_SCOPE
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
            .expect("datatype scope exhausted");
        let mut compiled = Self {
            declarations,
            scope,
            enumerations: BTreeMap::new(),
        };
        for (name, declaration) in &compiled.declarations {
            if declaration.parameters.is_empty()
                && declaration.nodes.is_empty()
                && declaration.variants.is_some()
            {
                let root = TypeApplication::new(name.clone(), Vec::new());
                let ty = compiled.build_instance(declaration, &root)?;
                compiled.enumerations.insert(name.clone(), ty);
            }
        }
        Ok(compiled)
    }

    fn lookup(&self, name: &str, arity: usize) -> Result<&Declaration, String> {
        record_deterministic_work(1);
        let declaration = self
            .declarations
            .get(name)
            .ok_or_else(|| format!("unknown algebraic datatype `{name}`"))?;
        let expected = declaration.parameters.len();
        if expected != arity {
            return Err(format!(
                "algebraic datatype `{name}` expects {expected} type argument(s), got {arity}"
            ));
        }
        Ok(declaration)
    }

    /// Select a declaration at its given arguments. A primitive instance
    /// is opaque and has no constructor schema. Only the root arguments
    /// come from outside the declaration environment.
    pub fn instantiate(&self, name: &str, arguments: &[Value]) -> Result<AlgebraicType, String> {
        let selected = self.lookup(name, arguments.len())?;
        self.instance(
            selected,
            TypeApplication::new(name.to_owned(), arguments.to_vec()),
        )
    }

    /// Resolve a key the caller already holds, without reconstructing it.
    pub fn resolve(&self, application: &TypeApplication) -> Result<AlgebraicType, String> {
        let selected = self.lookup(application.name(), application.arguments().len())?;
        self.instance(selected, application.clone())
    }

    fn instance(
        &self,
        selected: &Declaration,
        root: TypeApplication,
    ) -> Result<AlgebraicType, String> {
        if let Some(ty) = self.enumerations.get(root.name()) {
            return Ok(ty.clone());
        }
        if !crate::kernel::VerificationSession::is_active() {
            return self.build_instance(selected, &root);
        }
        let key = (self.scope, root);
        if let Some((ty, charge)) = INSTANCES.with(|memo| memo.borrow().get(&key).cloned()) {
            if crate::instrumentation::charging_work() {
                MemoCharge::hit(&charge);
            }
            return Ok(ty);
        }
        if !crate::instrumentation::charging_work() {
            return self.build_instance(selected, &key.1);
        }
        let (result, charge) = MemoCharge::compute([], || self.build_instance(selected, &key.1));
        let ty = result?;
        INSTANCES.with(|memo| memo.borrow_mut().insert(key, (ty.clone(), charge)));
        Ok(ty)
    }

    /// Parameter positions whose values can occur in this datatype. A
    /// phantom argument still contributes to type identity.
    pub fn packable_parameters(&self, name: &str, arity: usize) -> Result<&[usize], String> {
        self.lookup(name, arity)?
            .packable
            .as_deref()
            .ok_or_else(|| format!("type `{name}` is not Packable"))
    }

    /// Quotation checks the names and arities of the written applications
    /// without opening their definitions or instantiating the field graph.
    pub fn check_quotation(&self, key: &Value) -> Result<(), String> {
        self.check_arguments("type", std::slice::from_ref(key))
    }

    fn check_arguments(&self, name: &str, arguments: &[Value]) -> Result<(), String> {
        let mut seen = std::collections::HashSet::new();
        let mut inputs: Vec<_> = arguments.iter().collect();
        while let Some(input) = inputs.pop() {
            record_deterministic_work(1);
            match input {
                Value::Application(app) if seen.insert(app) => {
                    self.lookup(app.name(), app.arguments().len())?;
                    inputs.extend(app.arguments());
                }
                Value::Program(ty) if !ty.is_model_value() => {
                    return Err(format!("invalid type argument {ty:?} of `{name}`"));
                }
                Value::ObjectPointer(ty, _) if !ty.is_object_pointer() => {
                    return Err(format!("invalid pointer type argument of `{name}`"));
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn build_instance(
        &self,
        selected: &Declaration,
        root: &TypeApplication,
    ) -> Result<AlgebraicType, String> {
        let name = root.name();
        let arguments = root.arguments();
        self.check_arguments(name, arguments)?;
        if selected.variants.is_none() {
            return Ok(AlgebraicType::primitive(root.clone()));
        }

        let mut pending = vec![root.clone()];
        let mut instances = BTreeMap::new();
        let mut primitives = BTreeMap::new();
        let mut classes = BTreeMap::new();
        while let Some(app) = pending.pop() {
            let value = Value::Application(app.clone());
            record_deterministic_work(1);
            if instances.contains_key(&value) {
                continue;
            }
            let declaration = &self.declarations[app.name()];
            let Some(variants) = &declaration.variants else {
                // Substitution may put a checked opaque application in a
                // payload slot. Retain its identity without expanding it.
                primitives
                    .entry(value)
                    .or_insert_with(|| AlgebraicType::primitive(app).schemas);
                continue;
            };
            let values = declaration.substitute(app.arguments())?;
            let constructors = variants
                .iter()
                .map(|variant| {
                    let fields = variant
                        .fields
                        .iter()
                        .map(|&slot| {
                            let field = &values[slot];
                            if let Value::Application(nested) = field
                                && field.spec_primitive().is_none()
                            {
                                pending.push(nested.clone());
                            }
                            field.clone()
                        })
                        .collect();
                    AlgebraicVariantType {
                        name: variant.name.clone(),
                        fields,
                    }
                })
                .collect::<Arc<[_]>>();
            if !declaration.classes.is_empty() {
                classes.insert(value.clone(), declaration.classes.clone());
            }
            instances.insert(value, constructors);
        }
        let key = Value::Application(root.clone());
        AlgebraicSchemas::instantiate(instances, classes, primitives)
            .get(&key)
            .and_then(|scope| scope.resolve(&key))
            .ok_or_else(|| {
                format!("recursive algebraic datatype `{name}` has no finite constructor value")
            })
    }
}

impl Declaration {
    /// Each distinct operation has one slot per substitution environment.
    /// Reading a slot never descends through the supplied argument.
    fn substitute(&self, arguments: &[Value]) -> Result<Vec<Value>, String> {
        let mut values: Vec<Value> = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            record_deterministic_work(1);
            let value = match node {
                Operation::Fixed(value)
                | Operation::Apply {
                    fixed: Some(value), ..
                } => value.clone(),
                Operation::Argument(i) => arguments[*i].clone(),
                Operation::Declarator { parameter, ty } => {
                    let element = match &arguments[*parameter] {
                        Value::Program(element) | Value::ObjectPointer(element, _)
                            if element.is_model_value() =>
                        {
                            *element
                        }
                        Value::Parameter(name) => {
                            ProgramType::Parameter(TypeParameterName::intern(name))
                        }
                        _ => {
                            let name = &self.parameters[*parameter];
                            return Err(format!(
                                "`{}` needs `{name}` to be a C scalar type",
                                crate::kernel::program_type_spelling(*ty),
                            ));
                        }
                    };
                    Value::Program(ty.map_leaf(|_| element))
                }
                Operation::Apply {
                    name,
                    children,
                    fixed: None,
                } => Value::application(
                    name.clone(),
                    children.iter().map(|&i| values[i].clone()).collect(),
                ),
            };
            values.push(value);
        }
        Ok(values)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone)]
    enum Field<'a> {
        Name(&'static str),
        Program(ProgramType),
        App(&'a str, Vec<Field<'a>>),
        Integer,
    }

    impl DatatypeField for Field<'_> {
        fn form(&self) -> FieldForm<'_, Self> {
            match self {
                Self::Name(name) => FieldForm::Parameter(name),
                Self::App(name, args) => FieldForm::Application(name, args),
                Self::Program(ty) => FieldForm::Program {
                    ty: *ty,
                    required: None,
                    declared: None,
                },
                Self::Integer => FieldForm::Integer,
            }
        }
    }

    #[test]
    fn only_parameter_positions_stored_by_a_recursive_group_need_packable() {
        let _session = crate::kernel::VerificationSession::enter();
        let parameters = ["T".to_string(), "U".to_string()];
        let args = || vec![Field::Name("T"), Field::Name("U")];
        let left = [Field::App("Right", args())];
        let right = [
            Field::App("Left", args()),
            Field::Name("U"),
            Field::App("Phantom", args()),
        ];
        let empty: &[Field] = &[];
        let env = DatatypeDeclarations::new(vec![
            DatatypeDeclaration::model("Left", &parameters, vec![("End", empty), ("More", &left)]),
            DatatypeDeclaration::model("Right", &parameters, vec![("Next", &right)]),
            DatatypeDeclaration::model("Phantom", &parameters, vec![("Nil", empty)]),
        ])
        .unwrap();
        assert_eq!(env.packable_parameters("Left", 2).unwrap(), &[1]);
        assert_eq!(env.packable_parameters("Right", 2).unwrap(), &[1]);
        assert!(env.packable_parameters("Phantom", 2).unwrap().is_empty());
    }

    #[test]
    fn the_same_application_selects_only_the_current_declaration() {
        let _session = crate::kernel::VerificationSession::enter();
        let parameters = ["T".to_string()];
        let declare = |field| {
            DatatypeDeclarations::new(vec![DatatypeDeclaration::model(
                "Pair",
                &parameters,
                vec![("Pair", &[Field::Name("T"), field])],
            )])
            .unwrap()
        };
        let first = declare(Field::Integer);
        let other = declare(Field::Program(ProgramType::UInt32));
        let byte = Value::Program(ProgramType::UInt8);
        let key = TypeApplication::new("Pair".into(), vec![byte.clone()]);
        let left = first.resolve(&key).unwrap();
        let right = other.resolve(&key).unwrap();
        assert_eq!(left.value_type(), right.value_type());
        assert_ne!(left, right);
        assert_eq!(left.variants()[0].fields, [byte.clone(), Value::Integer]);
        assert_eq!(
            right.variants()[0].fields,
            [byte.clone(), Value::Program(ProgramType::UInt32)]
        );
        assert_eq!(first.instantiate("Pair", &[byte]).unwrap(), left);
        assert_ne!(first.instantiate("Pair", &[Value::Integer]).unwrap(), left);
    }

    #[test]
    fn parameter_slots_belong_to_their_own_declaration() {
        use Field::*;
        let parameters = ["T".to_string(), "U".to_string()];
        let outer = [
            App("Pair", vec![Name("U"), Name("T")]),
            App("Pair", vec![Name("T"), Name("U")]),
            App("Pair", vec![Integer, Integer]),
        ];
        let inner = [Name("T"), Name("U")];
        let declarations = DatatypeDeclarations::new(vec![
            DatatypeDeclaration::model("Outer", &parameters, vec![("Make", &outer)]),
            DatatypeDeclaration::model("Pair", &parameters, vec![("Pair", &inner)]),
        ])
        .unwrap();
        let t = Value::Parameter("U".into());
        let u = Value::Program(ProgramType::UInt64);
        let applied = declarations
            .instantiate("Outer", &[t.clone(), u.clone()])
            .unwrap();
        let fields = &applied.variants()[0].fields;
        let child = |i: usize| {
            applied.resolve_nested_type(&fields[i]).unwrap().variants()[0]
                .fields
                .clone()
        };
        assert_eq!(child(0), [u.clone(), t.clone()]);
        assert_eq!(child(1), [t, u]);
        assert_eq!(child(2), [Value::Integer, Value::Integer]);
        assert!(
            declarations
                .instantiate("Outer", &[Value::Integer])
                .is_err()
        );
        assert!(declarations.instantiate("Missing", &[]).is_err());
        assert!(
            declarations
                .instantiate(
                    "Pair",
                    &[Value::Integer, Value::application("Pair".into(), vec![])]
                )
                .is_err()
        );
    }

    #[test]
    fn datatype_fields_and_arguments_require_model_values() {
        use crate::kernel::CallbackSignature;
        let parameters = ["T".to_owned()];
        let fields = [Field::Name("T")];
        let environment = DatatypeDeclarations::new(vec![DatatypeDeclaration::model(
            "Box",
            &parameters,
            vec![("Value", &fields)],
        )])
        .unwrap();
        for ty in [
            ProgramType::Void,
            ProgramType::Int32.array(3),
            ProgramType::Function(CallbackSignature::UNSPECIFIED).ptr(),
        ] {
            let fixed = [Field::Program(ty)];
            assert!(
                DatatypeDeclarations::new(vec![DatatypeDeclaration::model(
                    "Fixed",
                    &[],
                    vec![("Value", &fixed)]
                )])
                .is_err(),
                "{ty:?}"
            );
            let argument = Value::Program(ty);
            assert!(
                environment
                    .instantiate("Box", std::slice::from_ref(&argument))
                    .is_err()
            );
            let nested = Value::application("Box".into(), vec![argument]);
            assert!(environment.instantiate("Box", &[nested]).is_err());
        }
    }

    #[test]
    fn a_program_record_preserves_storage_without_widening_model_fields() {
        use crate::kernel::CallbackSignature;
        let array = ProgramType::Int32.array(3);
        let callback = ProgramType::Function(CallbackSignature::UNSPECIFIED).ptr();
        let cell = [Field::Program(callback)];
        let outer = [Field::App("Cell", vec![]), Field::Program(array)];
        let env = DatatypeDeclarations::new(vec![
            DatatypeDeclaration::record("Cell", &cell),
            DatatypeDeclaration::record("Outer", &outer),
        ])
        .unwrap();
        let record = env.instantiate("Outer", &[]).unwrap();
        let variant = record.variant("Outer").unwrap();
        assert_eq!(variant.fields[1], Value::Program(array));
        let inner = record.resolve_nested_type(&variant.fields[0]).unwrap();
        assert_eq!(
            inner.variant("Cell").unwrap().fields,
            [Value::Program(callback)]
        );
        // A spelling supplies no authority to use the storage domain.
        assert!(
            DatatypeDeclarations::new(vec![DatatypeDeclaration::model(
                "struct Cell",
                &[],
                vec![("struct Cell", &cell)],
            )])
            .is_err()
        );
        for bad in [Field::Integer, Field::Program(ProgramType::Void)] {
            assert!(
                DatatypeDeclarations::new(vec![DatatypeDeclaration::record("Bad", &[bad])])
                    .is_err()
            );
        }
        assert!(
            DatatypeDeclarations::new(vec![
                DatatypeDeclaration::model("Cell", &[], vec![("Unit", &[])]),
                DatatypeDeclaration::record("Outer", &outer),
            ])
            .is_err()
        );
    }

    #[test]
    fn pointer_substitution_uses_the_program_formation_rule() {
        let parameters = ["T".to_string()];
        let fields = [Field::Program(
            ProgramType::Parameter(TypeParameterName::intern("T")).ptr(),
        )];
        let declarations = DatatypeDeclarations::new(vec![DatatypeDeclaration::model(
            "Ref",
            &parameters,
            vec![("R", &fields)],
        )])
        .unwrap();
        let instance = |t| {
            declarations
                .instantiate("Ref", &[t])
                .map(|ty| ty.variants()[0].fields[0].clone())
        };
        assert_eq!(
            instance(Value::Program(ProgramType::UInt8.ptr())).unwrap(),
            Value::Program(ProgramType::UInt8.ptr().ptr())
        );
        let rigid = TypeParameterName::intern("S");
        assert_eq!(
            instance(Value::Parameter("S".into())).unwrap(),
            Value::Program(ProgramType::Parameter(rigid).ptr())
        );
        // A pointer to void can be formed, but void itself has no model value.
        assert_eq!(
            instance(Value::Program(ProgramType::Void)).unwrap_err(),
            "invalid type argument Void of `Ref`"
        );
        assert_eq!(
            declarations.declarations["Ref"]
                .substitute(&[Value::Program(ProgramType::Void)])
                .unwrap_err(),
            "`T*` needs `T` to be a C scalar type"
        );
        assert_eq!(
            instance(Value::Integer).unwrap_err(),
            "`T*` needs `T` to be a C scalar type"
        );
        let nested = ProgramType::UInt8.ptr().ptr();
        assert_eq!(
            instance(Value::Program(nested)).unwrap(),
            Value::Program(nested.ptr())
        );
    }

    #[test]
    fn generic_declarators_keep_every_constructor() {
        let parameters = ["T".to_string()];
        let ty = ProgramType::Parameter(TypeParameterName::intern("T"));
        let fields = [
            Field::Program(ty.ptr().array(3).ptr()),
            Field::Program(ty.ptr().slice().ptr()),
            Field::Program(ty.ptr().ptr().ptr()),
        ];
        let declarations = DatatypeDeclarations::new(vec![DatatypeDeclaration::model(
            "Views",
            &parameters,
            vec![("Views", &fields)],
        )])
        .unwrap();
        let element = ProgramType::struct_type("Node").ptr();
        let instance = declarations
            .instantiate("Views", &[Value::Program(element)])
            .unwrap();
        assert_eq!(
            instance.variants()[0].fields,
            [
                Value::Program(element.ptr().array(3).ptr()),
                Value::Program(element.ptr().slice().ptr()),
                Value::Program(element.ptr().ptr().ptr()),
            ]
        );
    }

    #[test]
    fn recursive_calls_are_regular_even_under_another_application() {
        let parameters = ["T".to_string()];
        let recurse = [Field::App(
            "List",
            vec![Field::App("List", vec![Field::Name("T")])],
        )];
        let bad = DatatypeDeclarations::new(vec![DatatypeDeclaration::model(
            "List",
            &parameters,
            vec![("Nil", &[]), ("Cons", &recurse)],
        )]);
        assert!(
            bad.unwrap_err()
                .contains("must preserve type parameters exactly")
        );
        let list = [Field::Name("T"), Field::App("List", vec![Field::Name("T")])];
        let good = DatatypeDeclarations::new(vec![DatatypeDeclaration::model(
            "List",
            &parameters,
            vec![("Nil", &[]), ("Cons", &list)],
        )])
        .unwrap();
        let list = good.instantiate("List", &[Value::Integer]).unwrap();
        let tail = &list.variants()[1].fields[1];
        assert_eq!(tail, &list.value_type());
        assert_eq!(list.resolve_nested_type(tail).unwrap(), list);
    }

    #[test]
    fn a_cycle_revealed_by_substitution_still_needs_a_finite_constructor() {
        let parameters = ["T".to_string()];
        let fields = [Field::Name("T")];
        let recursive = [Field::App("Box", vec![Field::App("A", vec![])])];
        let env = DatatypeDeclarations::new(vec![
            DatatypeDeclaration::model("Box", &parameters, vec![("Box", &fields)]),
            DatatypeDeclaration::model("A", &[], vec![("A", &recursive)]),
        ])
        .unwrap();
        assert!(
            env.instantiate("A", &[])
                .unwrap_err()
                .contains("no finite constructor")
        );
        assert!(env.instantiate("Box", &[Value::Integer]).is_ok());
    }

    #[test]
    fn a_selected_primitive_retains_its_checked_application() {
        let parameters = ["T".to_owned()];
        let fields = [Field::Name("T")];
        let environment = DatatypeDeclarations::new(vec![
            DatatypeDeclaration::primitive("Opaque", &parameters),
            DatatypeDeclaration::model("Wrapper", &parameters, vec![("Hold", &fields)]),
        ])
        .unwrap();
        assert!(environment.instantiate("Opaque", &[]).is_err());
        let value = environment
            .instantiate("Opaque", &[Value::Integer])
            .unwrap();
        let application = value.primitive_instance().unwrap();
        assert_eq!(application.name(), "Opaque");
        assert_eq!(application.arguments(), [Value::Integer]);
        assert!(value.is_rigid() && value.variants().is_empty());
        let wrapper = environment
            .instantiate("Wrapper", &[value.value_type()])
            .unwrap();
        let field = &wrapper.variant("Hold").unwrap().fields[0];
        let nested = wrapper.resolve_nested_type(field).unwrap();
        assert_eq!(nested, value);
        assert!(nested.is_rigid() && nested.variants().is_empty());
        let other = Value::application("Opaque".into(), vec![Value::Program(ProgramType::UInt32)]);
        assert!(wrapper.resolve_nested_type(&other).is_none());
        assert_eq!(environment.packable_parameters("Wrapper", 1).unwrap(), &[0]);
        assert!(environment.packable_parameters("Opaque", 1).is_err());
        for name in ["Opaque", "Unknown"] {
            assert!(
                environment
                    .instantiate("Wrapper", &[Value::application(name.into(), vec![])])
                    .is_err()
            );
        }
    }

    #[test]
    fn closed_fields_keep_their_packability_dependencies() {
        let parameters = ["T".to_owned()];
        let field = [Field::Name("T")];
        let payload = [Field::App("Opaque", vec![Field::Integer])];
        let stored = [Field::App("Store", vec![Field::App("Batch", vec![])])];
        let phantom = [Field::App("Ignore", payload.to_vec())];
        let env = DatatypeDeclarations::new(vec![
            DatatypeDeclaration::primitive("Opaque", &parameters),
            DatatypeDeclaration::model("Batch", &[], vec![("Of", &payload)]),
            DatatypeDeclaration::model("Store", &parameters, vec![("Hold", &field)]),
            DatatypeDeclaration::model("Ignore", &parameters, vec![("Nothing", &[])]),
            DatatypeDeclaration::model("Nested", &[], vec![("Stored", &stored)]),
            DatatypeDeclaration::model("Phantom", &[], vec![("Marker", &phantom)]),
        ])
        .unwrap();
        for name in ["Batch", "Nested"] {
            assert!(env.instantiate(name, &[]).is_ok());
            assert!(env.packable_parameters(name, 0).is_err());
        }
        assert!(env.packable_parameters("Phantom", 0).unwrap().is_empty());
    }

    mod scaling_tests {
        include!("../../scaling_tests/kernel/types/declaration.rs");
    }
}
