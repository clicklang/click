//! The names the Rust importer gives items, and their Rust spelling.
//!
//! The importer names an item at a path `quad::walk` by `__rust_q` and each
//! segment with its length, `__rust_q_I4_quad_I4_walk`, and an inherent
//! method by its module, then `_T` and its type's own name, then the method:
//! `__rust_q_I6_adler2_T29___rust_q_I6_adler2_I7_Adler32_I3_new`
//! (`path_name`, `inherent_method_name`).
//! A sidecar writes the path, `adler2::Adler32::new`, and a diagnostic prints
//! it the same way. The encoding is self-delimiting, so decoding needs no
//! import.
//!
//! An operator-trait method is named by its type, the method, and the
//! trait's type argument (`rhs_name` in
//! `src/languages/rust/charon/assignment_operators.rs`):
//! `__rust_q_I6_adler2_I4_algo_I5_U32X4_mul_assign_u32`, and `Default` by its
//! type and `_default`. These print in Rust's qualified form,
//! `<adler2::algo::U32X4 as MulAssign<u32>>::mul_assign` and
//! `<adler2::Adler32 as Default>::default`. A name with any other suffix
//! keeps the importer's spelling.
//!
//! A crate trait's method implementation is named by its type, `_R` and the
//! trait's own importer name with its length, and the method
//! (`trait_method_name`), and prints as `<traits::Square as
//! traits::Shape>::area`.

use std::borrow::Cow;

const PREFIX: &str = "__rust_q";

/// Private spelling used while substituting a bounded or escaped parameter.
/// Keep it distinct from a concrete Rust path and from an application.
const COPY_PREFIX: &str = "__rust_copy_";

pub fn scoped_parameter(name: &str, copy: bool) -> String {
    // Escape a source name that already looks like a private key. Even
    // that name may occur with both bounds in the same file.
    let tag = if copy { "" } else { "u" };
    format!("{COPY_PREFIX}{tag}{}_{name}", name.len())
}

pub fn scoped_parameter_source(key: &str) -> Option<&str> {
    let (size, name) = key.strip_prefix(COPY_PREFIX)?.split_once('_')?;
    let size = size.strip_prefix('u').unwrap_or(size);
    (size.parse::<usize>().ok()? == name.len()).then_some(name)
}

/// A source binder can itself spell an importer path, an application or
/// another binder's key. Escape it while its declaration is still known.
pub fn parameter_needs_escape(name: &str) -> bool {
    is_rust_name(name)
        || scoped_parameter_source(name).is_some()
        || !type_parts::<&str>(name).1.is_empty()
}

/// Restore source binders only at the display boundary. The library
/// template writer still needs distinct arguments when spelling a type.
pub fn display_parameter_names(text: &str) -> Cow<'_, str> {
    if !text.contains(COPY_PREFIX) {
        return Cow::Borrowed(text);
    }
    Cow::Owned(crate::languages::render_importer_names(
        text,
        COPY_PREFIX,
        |name| scoped_parameter_source(name).map(str::to_owned),
        || {},
    ))
}

/// Appends one path segment to an importer name: `_I`, its length, `_`,
/// and the segment.
pub fn push_path_segment(encoded: &mut String, segment: &str) {
    encoded.push_str(&format!("_I{}_{segment}", segment.len()));
}

/// Appends a type argument of the segment before it, a generic trait's
/// instance `Scale<i32>`: `_A`, its length, `_`, and its Rust spelling.
pub fn push_type_argument(encoded: &mut String, argument: &str) {
    encoded.push_str(&format!("_A{}_{argument}", argument.len()));
}

/// A name with type arguments at its end, a generic trait's instance
/// `traits::Scale<i32>`, as the name before them and the arguments:
/// `traits::Scale` and `[i32]`. A name without them is itself, with none.
pub fn split_type_arguments(name: &str) -> (String, Vec<String>) {
    qualified_parts(name)
}

fn qualified_parts<'a, S: From<&'a str>>(name: &'a str) -> (S, Vec<S>) {
    let unsplit = || (name.into(), Vec::new());
    let Some(mut rest) = name.strip_prefix(PREFIX) else {
        return unsplit();
    };
    let mut first_argument = None;
    let mut arguments = Vec::new();
    while !rest.is_empty() {
        let start = name.len() - rest.len();
        let Some(tail) = rest.strip_prefix('_') else {
            return unsplit();
        };
        let Some(&kind) = tail.as_bytes().first() else {
            return unsplit();
        };
        let tail = &tail[1..];
        let digits = tail.bytes().take_while(u8::is_ascii_digit).count();
        let Ok(number) = tail[..digits].parse::<usize>() else {
            return unsplit();
        };
        // A closure segment is its index alone.
        if kind == b'K' {
            rest = &tail[digits..];
            first_argument = None;
            arguments.clear();
            continue;
        }
        let Some(text) = tail[digits..]
            .strip_prefix('_')
            .and_then(|text| text.get(..number))
        else {
            return unsplit();
        };
        rest = &tail[digits + 1 + number..];
        if kind == b'A' {
            first_argument.get_or_insert(start);
            arguments.push(text.into());
        } else {
            first_argument = None;
            arguments.clear();
        }
    }
    match first_argument {
        Some(start) => (S::from(&name[..start]), arguments),
        None => unsplit(),
    }
}

/// The type arguments of `instance`, the name of generic function
/// `generic`'s instance, `pick<i32>`: each argument `push_type_argument`
/// appended. `None` for a name that is not one.
pub fn instance_type_arguments(instance: &str, generic: &str) -> Option<Vec<String>> {
    instance_arguments(instance, generic)
}

fn instance_arguments<'a, S: From<&'a str>>(instance: &'a str, generic: &str) -> Option<Vec<S>> {
    let mut rest = instance.strip_prefix(generic)?;
    let mut arguments = Vec::new();
    while !rest.is_empty() {
        let tail = rest.strip_prefix("_A")?;
        let digits = tail.bytes().take_while(u8::is_ascii_digit).count();
        let length = tail[..digits].parse::<usize>().ok()?;
        let argument = tail[digits..].strip_prefix('_')?.get(..length)?;
        arguments.push(argument.into());
        rest = &tail[digits + 1 + length..];
    }
    (!arguments.is_empty()).then_some(arguments)
}

/// A program type may be a qualified path or a short name such as
/// `Box_A3_u32`. Borrow each argument when traversing a nested type so
/// walking its outer constructors never copies the remaining subtree.
pub fn type_parts<'a, S: From<&'a str>>(name: &'a str) -> (S, Vec<S>) {
    if name.starts_with(PREFIX) {
        return qualified_parts(name);
    }
    // A short name ends at the first argument list that decodes to the
    // end of the name. A scoped binder is always a leaf.
    if scoped_parameter_source(name).is_none() {
        for (at, _) in name.match_indices("_A") {
            if at > 0
                && let Some(arguments) = instance_arguments(name, &name[..at])
            {
                return (S::from(&name[..at]), arguments);
            }
        }
    }
    (name.into(), Vec::new())
}

/// An inherent method instantiated at its receiver's arguments, its
/// own arguments, or both.
#[derive(Debug, PartialEq, Eq)]
pub struct GenericMethodInstance {
    /// The receiver's type, `Cell` of `Cell<i32>`, and its arguments. A type
    /// that is not generic has none.
    pub record: String,
    pub record_arguments: Vec<String>,
    pub method: String,
    pub arguments: Vec<String>,
}

fn segment<'a>(name: &'a str, kind: &str) -> Option<(&'a str, &'a str)> {
    let (length, tail) = name.strip_prefix(kind)?.split_once('_')?;
    tail.split_at_checked(length.parse().ok()?)
}

/// The unqualified identifier of a single encoded method segment.
pub fn method_identifier(name: &str) -> Option<&str> {
    let (method, "") = segment(name, "_I")? else {
        return None;
    };
    Some(method)
}

/// An impl head as written, before substituting compiler keys for its
/// parameters. The same receiver can implement several traits with a
/// method of the same name.
#[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct MethodOwner {
    pub receiver: String,
    pub implemented: Option<String>,
}

/// Index a declared method by the head a sidecar can use to bind it.
/// An inherent impl's module is immaterial, as in impl_item_suffix.
pub fn declared_method(name: &str) -> Option<(MethodOwner, &str)> {
    fn source_type(name: &str) -> String {
        let (base, arguments) = type_parts::<&str>(name);
        let mut name = base.to_string();
        for argument in arguments {
            push_type_argument(
                &mut name,
                scoped_parameter_source(argument).unwrap_or(argument),
            );
        }
        name
    }
    let (receiver, implemented, method) = if let Some(item) = impl_item_suffix(name) {
        let (receiver, rest) = segment(item, "_T")?;
        let (implemented, rest) = match segment(rest, "_R") {
            Some((implemented, rest)) => (Some(implemented), rest),
            None => (None, rest),
        };
        (receiver, implemented, method_identifier(rest)?)
    } else if let Some(receiver) = name
        .strip_prefix('<')
        .and_then(|name| name.strip_suffix(" as Destruct>::drop_glue"))
    {
        (receiver, Some("Destruct"), "drop_glue")
    } else {
        // A destructor contract uses RustDestructor::contract_name.
        let receiver = name.strip_suffix("_drop")?;
        if type_parts::<&str>(receiver).1.is_empty() {
            return None;
        }
        (receiver, Some("Drop"), "drop")
    };
    Some((
        MethodOwner {
            receiver: source_type(receiver),
            implemented: implemented.map(source_type),
        },
        method,
    ))
}

/// `<impl Cell<i32>>::put<u8>` is generic method `<impl Cell<T>>::put` of
/// `Cell` at `[i32]` and `[u8]`. The second list is empty for `Cell<i32>::get`.
pub fn method_instance(instance: &str, generic: &str) -> Option<GenericMethodInstance> {
    let (generic_item, instance_item) = (impl_item_suffix(generic)?, impl_item_suffix(instance)?);
    if generic[..generic.len() - generic_item.len()]
        != instance[..instance.len() - instance_item.len()]
    {
        return None;
    }
    let (generic_type, generic_method) = segment(generic_item, "_T")?;
    let (instance_type, instance_method) = segment(instance_item, "_T")?;
    let method = method_identifier(generic_method)?;
    let (record, record_arguments) = split_type_arguments(instance_type);
    let arguments = if instance_method == generic_method {
        // The receiver supplies the only substitution.
        if record_arguments.is_empty() || generic_type == instance_type {
            return None;
        }
        Vec::new()
    } else {
        instance_type_arguments(instance_method, generic_method)?
    };
    (split_type_arguments(generic_type).0 == record).then(|| GenericMethodInstance {
        record,
        record_arguments,
        method: method.to_string(),
        arguments,
    })
}

/// The generic crate trait instance whose method's interface function
/// `name` is, `traits::Scale<i32>::scale`: the trait's importer name and its
/// type arguments. `None` for any other name.
pub fn interface_instance(name: &str) -> Option<(String, Vec<String>)> {
    let mut rest = name.strip_prefix(PREFIX)?;
    let mut trait_name = PREFIX.to_string();
    let mut arguments = Vec::new();
    let mut method = false;
    while let Some(tail) = rest.strip_prefix('_') {
        let kind = *tail.as_bytes().first()?;
        let tail = &tail[1..];
        let digits = tail.bytes().take_while(u8::is_ascii_digit).count();
        let length = tail[..digits].parse::<usize>().ok()?;
        let segment = tail[digits..].strip_prefix('_')?.get(..length)?;
        rest = &tail[digits + 1 + length..];
        match (kind, arguments.is_empty(), method) {
            (b'I', true, false) => push_path_segment(&mut trait_name, segment),
            (b'A', _, false) => arguments.push(segment.to_string()),
            (b'I', false, false) => method = true,
            _ => return None,
        }
    }
    (rest.is_empty() && method).then_some((trait_name, arguments))
}

/// The method every instance of one generic trait method shares, `Scale` and
/// `scale` of `Scale<i32>::scale`, and whether `name` is the instance at
/// abstract types a generic implementation has, `Scale<T>::scale`. `None` for
/// a name that is no generic trait's interface function.
pub fn generic_interface_method(name: &str) -> Option<((String, String), bool)> {
    let (trait_name, arguments) = interface_instance(name)?;
    let mut instance = trait_name.clone();
    for argument in &arguments {
        push_type_argument(&mut instance, argument);
    }
    let method = name.strip_prefix(&instance)?.to_string();
    let at_types = |argument: &String| SCALARS.contains(&argument.as_str());
    Some(((trait_name, method), !arguments.iter().all(at_types)))
}

/// Appends the type an inherent method's `impl` block names: `_T`, the
/// type's own importer name's length, `_`, and that name.
pub(crate) fn push_impl_type(encoded: &mut String, type_name: &str) {
    encoded.push_str(&format!("_T{}_{type_name}", type_name.len()));
}

/// The name of crate trait `trait_name`'s method `method` implemented for
/// the type named `type_name`: the type, the trait, and the method,
/// `<traits::Square as traits::Shape>::area`. A type implements a trait
/// once, so the `impl` block's module is not needed.
pub fn trait_method_name(type_name: &str, trait_name: &str, method: &str) -> String {
    let mut encoded = PREFIX.to_string();
    push_impl_type(&mut encoded, type_name);
    encoded.push_str(&format!("_R{}_{trait_name}", trait_name.len()));
    push_path_segment(&mut encoded, method);
    encoded
}

/// Whether `name` is a Rust importer name.
pub fn is_rust_name(name: &str) -> bool {
    name.starts_with(PREFIX)
}

/// The checked method invoked when dropping a particular Rust value.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum RustDestructor {
    /// Generated drop glue for a record or an owned enum.
    Glue(String),
    /// The user-written Drop::drop, before field cleanup.
    Drop(String),
}

impl RustDestructor {
    pub fn method(&self) -> &'static str {
        match self {
            Self::Drop(_) => "drop",
            Self::Glue(_) => "drop_glue",
        }
    }

    /// The generic method named by this instance and its receiver arguments.
    pub fn split_instance(&self) -> (Self, Vec<String>) {
        let (base, arguments) = match self {
            Self::Glue(receiver) | Self::Drop(receiver) => split_type_arguments(receiver),
        };
        let method = match self {
            Self::Glue(_) => Self::Glue(base),
            Self::Drop(_) => Self::Drop(base),
        };
        (method, arguments)
    }

    /// Adapt the typed target to the shared named-function and contract tables.
    pub fn contract_name(&self) -> String {
        match self {
            Self::Glue(record) => format!("<{record} as Destruct>::drop_glue"),
            Self::Drop(receiver) => format!("{receiver}_drop"),
        }
    }
}

/// The importer name of the item at a path, `quad::walk` or
/// `adler2::algo::U32X4`: the prefix and each segment
/// (`__rust_q_I4_quad_I4_walk`).
pub fn qualified_name<'s>(segments: impl IntoIterator<Item = &'s str>) -> String {
    let mut encoded = PREFIX.to_string();
    for segment in segments {
        push_path_segment(&mut encoded, segment);
    }
    encoded
}

/// The pinned target gives these scalars the same kernel type. This
/// normalization applies inside library value constructors, including
/// after binding a formerly abstract argument.
pub fn library_scalar(ty: &str) -> &str {
    match ty {
        "u64" => "usize",
        "isize" => "i64",
        other => other,
    }
}

/// The importer's name for the type Rust `Option<argument>`, the library's
/// `spec enum Option<T>` at `argument`, which a sidecar names `Option<argument>`.
pub fn option_type_name(argument: &str) -> String {
    let mut name = qualified_name(["core", "option", "Option"]);
    push_type_argument(&mut name, library_scalar(argument));
    name
}

/// The importer's name for the type Rust `Result<ok, err>`, the library's
/// `spec enum Result<T, E>` at `ok` and `err`, which a sidecar names
/// `Result<ok, err>`.
pub fn result_type_name(ok: &str, err: &str) -> String {
    let mut name = qualified_name(["core", "result", "Result"]);
    for argument in [ok, err] {
        push_type_argument(&mut name, library_scalar(argument));
    }
    name
}

/// Source identities only. Ownership, observations and expiry live in
/// the Click interfaces. A local type with the same last segment does
/// not select one of these paths.
#[derive(Clone, Copy, Debug)]
pub struct IndexedPath {
    pub name: &'static str,
    pub source: &'static [&'static str],
}

impl IndexedPath {
    pub fn instance(self, element: &str) -> String {
        let mut name = path_name(self.source);
        push_type_argument(&mut name, library_scalar(element));
        name
    }
}

pub fn indexed_path(segments: &[&str]) -> Option<IndexedPath> {
    let (name, source): (_, &[&str]) = match segments {
        ["Vec"] | ["alloc" | "std", "vec", "Vec"] => ("Vec", &["alloc", "vec", "Vec"]),
        ["VecDeque"]
        | ["std" | "alloc", "collections", "VecDeque"]
        | ["alloc", "collections", "vec_deque", "VecDeque"] => (
            "VecDeque",
            &["alloc", "collections", "vec_deque", "VecDeque"],
        ),
        _ => return None,
    };
    Some(IndexedPath { name, source })
}

/// The library spelling of a generic Rust `&[T]` or `&mut [T]`.
/// Its backing owner and expiry protocol come from the interface.
pub fn slice_handle(mutable: bool) -> &'static str {
    if mutable { "SliceMut" } else { "SliceRef" }
}

/// Whether a sidecar path names Rust's `Result`, `Result` or its full path.
pub fn is_result_path(segments: &[&str]) -> bool {
    matches!(segments, ["Result"] | ["core" | "std", "result", "Result"])
}

/// Whether a sidecar path names Rust's `Option`, `Option` or its full path.
pub fn is_option_path(segments: &[&str]) -> bool {
    matches!(segments, ["Option"] | ["core" | "std", "option", "Option"])
}

/// Library type paths have short spellings shared by Rust signatures,
/// logical type arguments and the resources in a contract.
pub fn library_type(segments: &[&str]) -> Option<&'static str> {
    if is_option_path(segments) {
        Some("Option")
    } else if is_result_path(segments) {
        Some("Result")
    } else {
        indexed_path(segments).map(|path| path.name)
    }
}

/// The short library name of a qualified constructor, without its
/// arguments. A user's type with the same last path segment stays distinct.
pub fn library_type_base(base: &str) -> Option<&'static str> {
    let path = rust_display_name(base)?;
    library_type(&path.split("::").collect::<Vec<_>>())
}

/// A source argument substituted into a generic contract. Logical fields
/// need the short library spelling even inside a crate type like
/// `choices::Tagged<Vec<Option<Box<T>>>>`.
pub fn contract_type_argument(name: &str) -> Cow<'_, str> {
    let (base, arguments) = match instance_type_arguments(name, "Box") {
        Some(arguments) => ("Box".to_owned(), arguments),
        None => split_type_arguments(name),
    };
    if arguments.is_empty() {
        return display_rust_names(name);
    }
    let base = library_type_base(&base)
        .map(Cow::Borrowed)
        .unwrap_or_else(|| display_rust_names(&base));
    let arguments = arguments
        .iter()
        .map(|ty| contract_type_argument(ty))
        .collect::<Vec<_>>();
    Cow::Owned(format!("{base}<{}>", arguments.join(", ")))
}

/// The name a sidecar's path of segments denotes: a single segment is the
/// name itself, a longer path its [`qualified_name`].
pub fn path_name(segments: &[&str]) -> String {
    match segments {
        [name] => (*name).to_string(),
        _ => qualified_name(segments.iter().copied()),
    }
}

/// The name of an inherent method of the type named `impl_type`, whose
/// `impl` block is in the type's own module. A type named by a path has
/// the importer's qualified method name, its module, then the `impl` type,
/// then the method; any other is `Type_method`.
pub fn inherent_method_name(impl_module: Option<&str>, impl_type: &str, method: &str) -> String {
    // An item inside the method, `compute::LIMIT`, arrives with its path
    // segments already written after the method's own name
    // ([`method_path_name`]); the length the importer writes is the
    // method's alone.
    let (own, inside) = method.split_at(method.find("_I").unwrap_or(method.len()));
    match impl_module {
        Some(module) => {
            let mut encoded = module.to_string();
            push_impl_type(&mut encoded, impl_type);
            push_path_segment(&mut encoded, own);
            encoded.push_str(inside);
            encoded
        }
        None => format!("{impl_type}_{method}"),
    }
}

/// [`inherent_method_name`] at the method's own type `arguments`, which are
/// empty for a method that has no type parameters.
pub fn inherent_method_instance_name(
    impl_module: Option<&str>,
    impl_type: &str,
    method: &str,
    arguments: &[String],
) -> String {
    let mut name = inherent_method_name(impl_module, impl_type, method);
    for argument in arguments {
        push_type_argument(&mut name, argument);
    }
    name
}

/// The encoded receiver and method of a qualified impl item, after the
/// module's path segments. An inherent method lookup includes the receiver.
pub fn impl_item_suffix(name: &str) -> Option<&str> {
    let mut rest = name.strip_prefix(PREFIX)?;
    while let Some(segment) = rest.strip_prefix("_I") {
        let (length, tail) = segment.split_once('_')?;
        rest = tail.get(length.parse::<usize>().ok()?..)?;
    }
    rest.starts_with("_T").then_some(rest)
}

/// A method's name as written in an `impl` block, `compute` or
/// `compute::LIMIT`: the method's own name, then each further segment as
/// the importer writes a path segment.
pub fn method_path_name(path: &[&str]) -> String {
    let mut name = path[0].to_string();
    for segment in &path[1..] {
        push_path_segment(&mut name, segment);
    }
    name
}

/// The path `name` stands for, `quad::walk`, when it is a whole importer
/// name; `None` for any other name.
pub fn rust_display_name(name: &str) -> Option<String> {
    // Destructor targets use the shared registry's qualified contract label.
    if let Some((record, "Destruct>::drop_glue")) = name
        .strip_prefix('<')
        .and_then(|name| name.split_once(" as "))
    {
        let target = RustDestructor::Glue(type_display(record)?);
        return Some(target.contract_name());
    }
    let (path, rest) = decode(name)?;
    if rest.is_empty() {
        return Some(path);
    }
    if rest.starts_with(".statement(") {
        return Some(format!("{path}{rest}"));
    }
    operator_method_display(&path, rest)
}

/// Whether a call selector can name the function `name` by its path. A
/// method's path omits the module of its `impl` block, and an operator
/// method's names its trait, so neither carries the whole importer name. Such
/// a call is selected by its position among the calls instead.
pub fn call_path_is_whole(name: &str) -> bool {
    let mut rest = match name.strip_prefix(PREFIX) {
        Some(rest) => rest,
        // A name at the crate root, with any type arguments after it.
        None => {
            let head = name.find("_A").unwrap_or(name.len());
            if !name
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
            {
                return false;
            }
            &name[head..]
        }
    };
    let mut arguments = false;
    while !rest.is_empty() {
        let Some(tail) = rest.strip_prefix('_') else {
            return false;
        };
        let kind = tail.as_bytes().first();
        let Some((segment, after)) = tail
            .get(1..)
            .and_then(|tail| tail.split_once('_'))
            .and_then(|(length, tail)| tail.split_at_checked(length.parse().ok()?))
        else {
            // `load_Average` has no type arguments: the name is an identifier.
            return !name.starts_with(PREFIX) && !arguments;
        };
        match kind {
            Some(b'I') if !arguments => {}
            Some(b'A') if call_path_is_whole(segment) => arguments = true,
            _ => return false,
        }
        rest = after;
    }
    true
}

/// The operator-trait methods the importer names after their type, by method
/// name, with the trait each belongs to.
const OPERATOR_METHODS: [(&str, &str); 10] = [
    ("add_assign", "AddAssign"),
    ("sub_assign", "SubAssign"),
    ("mul_assign", "MulAssign"),
    ("div_assign", "DivAssign"),
    ("rem_assign", "RemAssign"),
    ("bitand_assign", "BitAndAssign"),
    ("bitor_assign", "BitOrAssign"),
    ("bitxor_assign", "BitXorAssign"),
    ("shl_assign", "ShlAssign"),
    ("shr_assign", "ShrAssign"),
];

/// The scalar types an operator trait's argument may name directly.
const SCALARS: [&str; 6] = ["i32", "u8", "u16", "u32", "usize", "bool"];

/// The qualified form of the method of type `type_path` whose importer name
/// continues with `suffix`: `_default`, `_drop`, or `_<method>_<argument>` for an
/// operator trait. `None` for any other suffix.
fn operator_method_display(type_path: &str, suffix: &str) -> Option<String> {
    let suffix = suffix.strip_prefix('_')?;
    if suffix == "default" {
        return Some(format!("<{type_path} as Default>::default"));
    }
    if suffix == "drop" {
        return Some(format!("<{type_path} as Drop>::drop"));
    }
    OPERATOR_METHODS.iter().find_map(|(method, trait_name)| {
        let argument = suffix.strip_prefix(method)?.strip_prefix('_')?;
        let argument = trait_argument_display(argument)?;
        Some(format!(
            "<{type_path} as {trait_name}<{argument}>>::{method}"
        ))
    })
}

/// The Rust spelling of an operator trait's type argument as the importer
/// encodes it: a scalar by name, a record by value as
/// `value_<length><name>`, and a reference as `ref_` or `ref_mut_` and what
/// it refers to.
fn trait_argument_display(argument: &str) -> Option<String> {
    if let Some(referent) = argument.strip_prefix("ref_mut_") {
        return Some(format!("&mut {}", type_display(referent)?));
    }
    if let Some(referent) = argument.strip_prefix("ref_") {
        return Some(format!("&{}", type_display(referent)?));
    }
    if let Some(value) = argument.strip_prefix("value_") {
        let digits = value.bytes().take_while(u8::is_ascii_digit).count();
        let length = value[..digits].parse::<usize>().ok()?;
        let name = value.get(digits..)?;
        return (name.len() == length).then(|| type_display(name)).flatten();
    }
    SCALARS.contains(&argument).then(|| argument.to_string())
}

/// A type name the importer wrote whole: a scalar, an importer path, or a
/// type at the crate root by its bare name.
fn type_display(name: &str) -> Option<String> {
    if SCALARS.contains(&name) {
        return Some(name.to_string());
    }
    match decode(name) {
        Some((path, "")) => Some(path),
        Some(_) => None,
        None => (!name.is_empty()
            && !name.starts_with(PREFIX)
            && name
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_'))
        .then(|| name.to_string()),
    }
}

/// Decodes the importer name at the start of `text`: its path and the text
/// after it.
fn decode(text: &str) -> Option<(String, &str)> {
    let mut rest = text.strip_prefix(PREFIX)?;
    let mut segments: Vec<String> = Vec::new();
    while let Some(tail) = rest.strip_prefix('_') {
        let (kind, tail) = match tail.as_bytes().first() {
            Some(b'I') => ('I', &tail[1..]),
            Some(b'T') => ('T', &tail[1..]),
            Some(b'R') => ('R', &tail[1..]),
            Some(b'A') => ('A', &tail[1..]),
            _ => break,
        };
        let digits = tail.bytes().take_while(u8::is_ascii_digit).count();
        if digits == 0 {
            break;
        }
        let Ok(length) = tail[..digits].parse::<usize>() else {
            break;
        };
        let Some(segment_start) = tail[digits..].strip_prefix('_') else {
            break;
        };
        let Some(segment) = segment_start.get(..length) else {
            break;
        };
        if kind == 'A' {
            // A type argument of the segment before it.
            let Some(last) = segments.last_mut() else {
                break;
            };
            if !segment
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
            {
                break;
            }
            // A crate type argument is its own importer name, read as its path.
            let segment = match decode(segment) {
                Some((path, "")) => path,
                _ => resource_instance_display(segment).unwrap_or_else(|| segment.to_string()),
            };
            match last.strip_suffix('>') {
                Some(open) => *last = format!("{open}, {segment}>"),
                None => last.push_str(&format!("<{segment}>")),
            }
        } else if kind == 'R' {
            // The trait an `impl` block for the type before it implements.
            let (Some((trait_path, "")), [type_path]) = (decode(segment), segments.as_slice())
            else {
                break;
            };
            segments = vec![format!("<{type_path} as {trait_path}>")];
        } else if kind == 'T' {
            // A type is named by its own path, which includes its module:
            // the method's module is not written again.
            let Some((type_path, "")) = decode(segment) else {
                // A type at the crate root is its bare name.
                segments.push(segment.to_string());
                rest = &segment_start[length..];
                continue;
            };
            segments = vec![type_path];
        } else {
            if !segment
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
            {
                break;
            }
            segments.push(segment.to_string());
        }
        rest = &segment_start[length..];
    }
    if segments.len() < 2 && !segments.iter().any(|segment| segment.contains("::")) {
        return None;
    }
    Some((segments.join("::"), rest))
}

/// The scalars a box's type resource is spelled at, `Box<u64>`.
const SCALAR_NAMES: &[&str] = &[
    "i8", "i16", "i32", "i64", "isize", "u8", "u16", "u32", "u64", "usize", "bool",
];

/// `text` with each whole identifier that names a generic resource's
/// instance at Rust types, `Option_A39_Box_A31___rust_q_I10_box_fields_I4_Cell`,
/// spelled as a sidecar writes it, `Option<Box<box_fields::Cell>>`.
fn display_resource_instances(text: &str) -> Cow<'_, str> {
    let identifier = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    let bytes = text.as_bytes();
    let mut output = String::new();
    let mut copied = 0;
    let mut at = 0;
    while at < bytes.len() {
        if !identifier(bytes[at]) {
            at += 1;
            continue;
        }
        let start = at;
        while at < bytes.len() && identifier(bytes[at]) {
            at += 1;
        }
        let word = &text[start..at];
        if word.contains("_A")
            && let Some(display) = resource_instance_display(word)
        {
            output.push_str(&text[copied..start]);
            output.push_str(&display);
            copied = at;
        }
    }
    if copied == 0 {
        return Cow::Borrowed(text);
    }
    output.push_str(&text[copied..]);
    Cow::Owned(output)
}

/// The sidecar spelling of `name` when it is a generic resource's instance
/// at Rust types. A library type can own an abstract parameter directly,
/// as in `Option<T>`, without a qualified crate path anywhere in its name.
pub fn resource_instance_display(name: &str) -> Option<String> {
    if name.starts_with(PREFIX) {
        return None;
    }
    name.match_indices("_A").find_map(|(split, _)| {
        let base = &name[..split];
        if base.is_empty() || base.contains(PREFIX) {
            return None;
        }
        let rust_instance =
            name.contains("Box_A") || name.contains(PREFIX) || library_type(&[base]).is_some();
        if !rust_instance {
            return None;
        }
        let spelled = instance_type_arguments(name, base)?
            .iter()
            .map(|argument| {
                rust_display_name(argument)
                    .or_else(|| resource_instance_display(argument))
                    // A scalar or type parameter may appear alongside an
                    // owner, as in Result<Box<T>, u32>.
                    .or_else(|| {
                        let type_parameter = argument
                            .chars()
                            .next()
                            .is_some_and(|first| first.is_ascii_uppercase())
                            && argument.chars().all(|c| c.is_ascii_alphanumeric());
                        (SCALAR_NAMES.contains(&argument.as_str())
                            || type_parameter
                            || scoped_parameter_source(argument).is_some())
                        .then(|| argument.to_string())
                    })
            })
            .collect::<Option<Vec<_>>>()?;
        Some(format!("{base}<{}>", spelled.join(", ")))
    })
}

/// `text` with every whole importer name it contains spelled as its path.
pub fn display_rust_names(text: &str) -> Cow<'_, str> {
    if !text.contains(PREFIX) {
        if text.contains("_A") {
            return display_resource_instances(text);
        }
        return Cow::Borrowed(text);
    }
    if let Cow::Owned(instances) = display_resource_instances(text) {
        return Cow::Owned(display_rust_names(&instances).into_owned());
    }
    Cow::Owned(crate::languages::render_importer_names(
        text,
        PREFIX,
        rust_display_name,
        || {},
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_generic_method_instance_keeps_both_argument_lists() {
        let module = qualified_name(["cells"]);
        let at = |arguments: &[&str]| {
            let mut record = qualified_name(["cells", "Cell"]);
            for argument in arguments {
                push_type_argument(&mut record, argument);
            }
            record
        };
        let generic = inherent_method_name(Some(&module), &at(&["T"]), "put");
        let put = |record: &str, arguments: &[&str]| {
            let arguments = arguments.iter().map(|a| a.to_string()).collect::<Vec<_>>();
            inherent_method_instance_name(Some(&module), record, "put", &arguments)
        };
        let method = method_instance(&put(&at(&["u32"]), &["u8", "u64"]), &generic).unwrap();
        assert_eq!(method.record, at(&[]));
        assert_eq!(method.record_arguments, ["u32"]);
        assert_eq!(method.method, "put");
        assert_eq!(method.arguments, ["u8", "u64"]);
        // A type that is not generic, and a method that is not.
        let plain = inherent_method_name(Some(&module), &at(&[]), "put");
        let method = method_instance(&put(&at(&[]), &["u8"]), &plain).unwrap();
        assert!(method.record_arguments.is_empty());
        let receiver_only = method_instance(&put(&at(&["u32"]), &[]), &generic).unwrap();
        assert_eq!(receiver_only.record_arguments, ["u32"]);
        assert!(receiver_only.arguments.is_empty());
        assert_eq!(method_instance(&generic, &generic), None);
        let other = inherent_method_name(Some(&module), &at(&["T"]), "pu");
        assert_eq!(method_instance(&put(&at(&["u32"]), &["u8"]), &other), None);
    }

    #[test]
    fn a_call_path_is_whole_when_no_part_of_the_name_is_left_out() {
        let cell = qualified_name(["box_fields", "Cell"]);
        let mut boxed = "Box".to_string();
        push_type_argument(&mut boxed, &cell);
        let mut new = qualified_name(["Box", "new"]);
        push_type_argument(&mut new, &boxed);
        for name in ["walk", "load_Average", "f_A1", &new] {
            assert!(call_path_is_whole(name), "{name}");
        }
        assert!(call_path_is_whole(&qualified_name(["quad", "walk"])));

        // `adler2::Adler32::compute::CHUNK_SIZE` omits the `algo` module.
        let module = qualified_name(["adler2", "algo"]);
        let adler = qualified_name(["adler2", "Adler32"]);
        let constant = method_path_name(&["compute", "CHUNK_SIZE"]);
        let constant = inherent_method_name(Some(&module), &adler, &constant);
        assert_eq!(
            rust_display_name(&constant).as_deref(),
            Some("adler2::Adler32::compute::CHUNK_SIZE")
        );
        let lanes = qualified_name(["adler2", "algo", "U32X4"]);
        let mut in_argument = qualified_name(["Box", "new"]);
        push_type_argument(&mut in_argument, &constant);
        for name in [
            constant,
            format!("{lanes}_default"),
            format!("{lanes}_rem_assign_u32"),
            in_argument,
            "<Guard as Destruct>::drop_glue".to_string(),
        ] {
            assert!(!call_path_is_whole(&name), "{name}");
        }
    }

    #[test]
    fn resource_instances_at_rust_types_read_as_written() {
        let cell = qualified_name(["box_fields", "Cell"]);
        let mut boxed = "Box".to_string();
        push_type_argument(&mut boxed, &cell);
        let mut optional = "Option".to_string();
        push_type_argument(&mut optional, &boxed);
        assert_eq!(
            display_rust_names(&format!("unfold({optional}(self.slot));")),
            "unfold(Option<Box<box_fields::Cell>>(self.slot));"
        );
        // A name whose arguments are not Rust items is kept.
        assert_eq!(display_rust_names("cell_A3_i32(p)"), "cell_A3_i32(p)");
        assert_eq!(
            display_rust_names("fold(Option_A1_T(o)); unfold(Result_A1_T_A3_u32(r));"),
            "fold(Option<T>(o)); unfold(Result<T, u32>(r));"
        );
        // A box of a type parameter.
        let mut generic = "Box".to_string();
        push_type_argument(&mut generic, "T");
        assert_eq!(
            display_rust_names(&format!("owns {generic}(b);")),
            "owns Box<T>(b);"
        );
        let mut take = qualified_name(["Option", "take"]);
        push_type_argument(&mut take, &generic);
        assert_eq!(
            rust_display_name(&take).as_deref(),
            Some("Option::take<Box<T>>")
        );
        let mut result = "Result".to_string();
        push_type_argument(&mut result, &generic);
        push_type_argument(&mut result, "u32");
        assert_eq!(
            display_rust_names(&format!("unfold({result}(r));")),
            "unfold(Result<Box<T>, u32>(r));"
        );
        let mut scalar = "Box".to_string();
        push_type_argument(&mut scalar, "u64");
        let mut scalar_option = "Option".to_string();
        push_type_argument(&mut scalar_option, &scalar);
        assert_eq!(
            display_rust_names(&format!("unfold({scalar}(b)); fold({scalar_option}(o));")),
            "unfold(Box<u64>(b)); fold(Option<Box<u64>>(o));",
            "{scalar}"
        );
    }

    #[test]
    fn generic_trait_instances_read_with_their_arguments() {
        let mut instance = qualified_name(["shapes", "Scale"]);
        push_type_argument(&mut instance, "i32");
        let mut method = instance.clone();
        push_path_segment(&mut method, "scale");
        assert_eq!(
            rust_display_name(&method).as_deref(),
            Some("shapes::Scale<i32>::scale")
        );
        let mut pair = instance.clone();
        push_type_argument(&mut pair, "u8");
        assert_eq!(
            rust_display_name(&pair).as_deref(),
            Some("shapes::Scale<i32, u8>")
        );
        let implementation =
            trait_method_name(&qualified_name(["shapes", "Square"]), &instance, "scale");
        assert_eq!(
            rust_display_name(&implementation).as_deref(),
            Some("<shapes::Square as shapes::Scale<i32>>::scale")
        );
    }

    #[test]
    fn trait_instances_split_from_their_arguments() {
        let base = qualified_name(["holders", "Holder"]);
        let mut instance = base.clone();
        push_type_argument(&mut instance, "u32");
        push_type_argument(&mut instance, "T");
        assert_eq!(
            split_type_arguments(&instance),
            (base.clone(), vec!["u32".to_string(), "T".to_string()])
        );
        assert_eq!(split_type_arguments(&base), (base.clone(), Vec::new()));
        // Only the arguments at the end are split off.
        let mut method = instance.clone();
        push_path_segment(&mut method, "put");
        assert_eq!(split_type_arguments(&method), (method.clone(), Vec::new()));
        assert_eq!(
            split_type_arguments("plain"),
            ("plain".to_string(), Vec::new())
        );
    }

    #[test]
    fn importer_names_read_as_their_paths() {
        assert_eq!(
            rust_display_name("__rust_q_I4_quad_I4_walk").as_deref(),
            Some("quad::walk")
        );
        assert_eq!(
            rust_display_name("__rust_q_I6_adler2_I4_algo_I5_U32X4").as_deref(),
            Some("adler2::algo::U32X4")
        );
        assert_eq!(
            rust_display_name("__rust_q_I6_adler2_T29___rust_q_I6_adler2_I7_Adler32_I3_new")
                .as_deref(),
            Some("adler2::Adler32::new")
        );
        assert_eq!(
            rust_display_name(
                "__rust_q_I6_adler2_I4_algo_T29___rust_q_I6_adler2_I7_Adler32_I7_compute_I3_MOD"
            )
            .as_deref(),
            Some("adler2::Adler32::compute::MOD")
        );
        assert_eq!(
            rust_display_name(&trait_method_name(
                "__rust_q_I6_traits_I6_Square",
                "__rust_q_I6_traits_I5_Shape",
                "area"
            ))
            .as_deref(),
            Some("<traits::Square as traits::Shape>::area")
        );
        // A suffix that is no operator method keeps the importer's spelling.
        assert_eq!(
            rust_display_name("__rust_q_I6_adler2_I4_algo_I5_U32X4_frobnicate_u32"),
            None
        );
        assert_eq!(
            rust_display_name("__rust_q_I6_adler2_I4_algo_I5_U32X4_mul_assign_f99"),
            None
        );
        assert_eq!(rust_display_name("walk"), None);
        assert_eq!(rust_display_name("__rust_q_I9_short"), None);
    }

    #[test]
    fn closure_names_read_as_source_paths() {
        let owner = path_name(&["closures", "choose"]);
        let path = ".statement(0).statement(1).call(0).argument(0)";
        assert_eq!(
            rust_display_name(&format!("{owner}{path}")),
            Some(format!("closures::choose{path}"))
        );
    }

    #[test]
    fn operator_methods_read_as_qualified_trait_methods() {
        let lanes = "__rust_q_I6_adler2_I4_algo_I5_U32X4";
        let cases = [
            (
                format!("{lanes}_mul_assign_u32"),
                "<adler2::algo::U32X4 as MulAssign<u32>>::mul_assign",
            ),
            (
                format!("{lanes}_add_assign_value_{}{lanes}", lanes.len()),
                "<adler2::algo::U32X4 as AddAssign<adler2::algo::U32X4>>::add_assign",
            ),
            (
                format!("{lanes}_add_assign_ref_{lanes}"),
                "<adler2::algo::U32X4 as AddAssign<&adler2::algo::U32X4>>::add_assign",
            ),
            (
                format!("{lanes}_rem_assign_ref_mut_{lanes}"),
                "<adler2::algo::U32X4 as RemAssign<&mut adler2::algo::U32X4>>::rem_assign",
            ),
            (
                format!("{lanes}_sub_assign_ref_u16"),
                "<adler2::algo::U32X4 as SubAssign<&u16>>::sub_assign",
            ),
            (
                format!("{lanes}_shl_assign_value_5Lanes"),
                "<adler2::algo::U32X4 as ShlAssign<Lanes>>::shl_assign",
            ),
            (
                "__rust_q_I6_adler2_I7_Adler32_default".to_string(),
                "<adler2::Adler32 as Default>::default",
            ),
        ];
        for (name, display) in cases {
            assert_eq!(rust_display_name(&name).as_deref(), Some(display), "{name}");
            let label = format!("`lib.click:3:1 (in {name})`");
            assert_eq!(
                display_rust_names(&label),
                format!("`lib.click:3:1 (in {display})`")
            );
        }
        for (method, trait_name) in OPERATOR_METHODS {
            assert_eq!(
                rust_display_name(&format!("{lanes}_{method}_bool")),
                Some(format!(
                    "<adler2::algo::U32X4 as {trait_name}<bool>>::{method}"
                ))
            );
        }
        // A by-value record's length must cover its whole name.
        assert_eq!(
            rust_display_name(&format!("{lanes}_add_assign_value_4{lanes}")),
            None
        );
        assert_eq!(rust_display_name(&format!("{lanes}_default_u32")), None);
    }

    #[test]
    fn a_message_prints_paths_for_importer_names() {
        assert_eq!(
            display_rust_names(
                "`walk.click:3:1 (in __rust_q_I4_quad_I4_walk)` path 0: x___rust_q_I4_quad_I4_walk stays"
            ),
            "`walk.click:3:1 (in quad::walk)` path 0: x___rust_q_I4_quad_I4_walk stays"
        );
        assert!(matches!(
            display_rust_names("plain"),
            Cow::Borrowed("plain")
        ));
    }
}
