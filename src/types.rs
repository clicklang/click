//! Interned components of source and kernel types.
//!
//! Each table stores one immutable node per distinct type for the lifetime of
//! the process, as for type parameters. Edges are handles. Looking up a child,
//! hashing a parent and testing equality never walk the child's type tree.
//! Recursive records end at a declaration name. Layouts belong to declarations.

use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::{LazyLock, Mutex};

/// A canonical type component. Only the interner can create a node.
pub struct TypeId<T: 'static, P: 'static = ()>(pub &'static Node<T, P>);

pub struct Node<T, P> {
    pub value: T,
    fingerprint: u64,
    projection: P,
}

impl<T: Hash, P> Node<T, P> {
    fn new(value: T, projection: P) -> Self {
        let mut hasher = DefaultHasher::new();
        value.hash(&mut hasher);
        Self {
            value,
            projection,
            fingerprint: hasher.finish(),
        }
    }
}

impl<T, P> Copy for TypeId<T, P> {}
impl<T, P> Clone for TypeId<T, P> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T, P> TypeId<T, P> {
    pub fn value(self) -> &'static T {
        &self.0.value
    }
}

impl<T, P: Copy> TypeId<T, P> {
    pub fn projection(self) -> P {
        self.0.projection
    }
}

impl<T: Copy, P> TypeId<T, P> {
    pub fn get(self) -> T {
        self.0.value
    }
}

impl<T: fmt::Debug, P> fmt::Debug for TypeId<T, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.value.fmt(f)
    }
}

impl<T, P> PartialEq for TypeId<T, P> {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}
impl<T, P> Eq for TypeId<T, P> {}

impl<T, P> Hash for TypeId<T, P> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.fingerprint.hash(state)
    }
}

impl<T: Ord, P> Ord for TypeId<T, P> {
    fn cmp(&self, other: &Self) -> Ordering {
        if self == other {
            return Ordering::Equal;
        }
        // Order by content, never allocation address or insertion order.
        // On a fingerprint collision the actual nodes decide.
        self.0
            .fingerprint
            .cmp(&other.0.fingerprint)
            .then_with(|| self.0.value.cmp(&other.0.value))
    }
}

impl<T: Ord, P> PartialOrd for TypeId<T, P> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// The type owning a canonical table defines its projection. Callers
/// cannot choose a different pool or supply a projection for an existing
/// type, even when the source and kernel live in separate crates.
pub trait Component: Sized + Eq + Hash + 'static {
    type Projection: 'static;
    fn project(&self) -> Self::Projection;
    fn table() -> &'static TypeTable<Self, Self::Projection>;
    fn atom(&self) -> Option<&'static std::sync::OnceLock<Node<Self, Self::Projection>>> {
        None
    }
}

impl<T: Component<Projection = P>, P: 'static> TypeId<T, P> {
    pub fn of(value: T) -> Self {
        if let Some(slot) = value.atom() {
            return TypeId(slot.get_or_init(|| {
                let projection = value.project();
                Node::new(value, projection)
            }));
        }
        let projection = value.project();
        T::table().intern_projected(value, projection)
    }
}

pub struct TypeTable<T: 'static, P: 'static = ()>(Mutex<HashMap<&'static T, TypeId<T, P>>>);

impl<T: Eq + Hash, P> Default for TypeTable<T, P> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Eq + Hash, P> TypeTable<T, P> {
    pub fn new() -> Self {
        Self(Mutex::new(HashMap::new()))
    }

    fn intern_projected(&'static self, value: T, projection: P) -> TypeId<T, P> {
        crate::instrumentation::record_deterministic_work(1);
        let mut table = self.0.lock().expect("type table");
        if let Some(&id) = table.get(&value) {
            return id;
        }
        let id = TypeId(Box::leak(Box::new(Node::new(value, projection))));
        table.insert(&id.0.value, id);
        id
    }
}

impl<T: Eq + Hash> TypeTable<T> {
    pub(crate) fn intern(&'static self, value: T) -> TypeId<T> {
        self.intern_projected(value, ())
    }
}

/// A declaration's canonical name in the importing program. The importer
/// resolves typedefs, qualifies local and anonymous declarations, and checks
/// compatibility across translation units. It need not have seen a definition
/// to construct a pointer to a tag. Layouts are scoped to the program, never
/// looked up in a process-global tag-to-layout table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NominalId(TypeId<String>);

impl NominalId {
    pub fn intern(name: &str) -> Self {
        static NAMES: LazyLock<TypeTable<String>> = LazyLock::new(TypeTable::new);
        Self(NAMES.intern(name.to_owned()))
    }

    pub fn name(self) -> &'static str {
        self.0.value()
    }
}

/// Type spellings have no significance as type parameters or declarations.
pub(crate) fn intern_spelling(text: String) -> &'static str {
    static SPELLINGS: LazyLock<TypeTable<String>> = LazyLock::new(TypeTable::new);
    SPELLINGS.intern(text).value()
}

/// Build a C declarator from the outside in. Stars go before the
/// declarator, bounds after it. Group an existing star before appending
/// an array bound so that `T (*)[n]` stays distinct from `T *[n]`.
#[derive(Default)]
pub struct Declarator {
    before: Vec<char>,
    after: String,
}

impl Declarator {
    pub fn pointer(&mut self) {
        self.before.push('*');
    }

    fn group_pointer(&mut self) {
        if self.before.last() == Some(&'*') {
            self.before.push('(');
            self.after.push(')');
        }
    }

    pub fn array(&mut self, n: u32) {
        use std::fmt::Write;
        self.group_pointer();
        write!(self.after, "[{n}]").expect("write to a string");
    }

    /// Complete a function declarator. An array of callbacks has the
    /// bound inside the parentheses around the pointer, as in `(*[3])()`.
    pub fn function<S: AsRef<str>>(
        mut self,
        (result, result_constant): (S, bool),
        parameters: impl IntoIterator<Item = (S, bool)>,
        exceptional: Option<S>,
    ) -> String {
        self.group_pointer();
        self.after.push('(');
        for (index, (ty, constant)) in parameters.into_iter().enumerate() {
            if index != 0 {
                self.after.push_str(", ");
            }
            if constant {
                self.after.push_str("const ");
            }
            self.after.push_str(ty.as_ref());
        }
        self.after.push(')');
        if let Some(ty) = exceptional {
            self.after.push_str(" throwing ");
            self.after.push_str(ty.as_ref());
        }
        let qualifier = if result_constant { "const " } else { "" };
        format!("{qualifier}{} {self}", result.as_ref())
    }

    pub fn is_empty(&self) -> bool {
        self.before.is_empty() && self.after.is_empty()
    }
}

impl fmt::Display for Declarator {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use std::fmt::Write;
        for c in self.before.iter().rev() {
            f.write_char(*c)?;
        }
        f.write_str(&self.after)
    }
}

/// Destructure an interned child in a pattern without exposing allocation
/// details at each use. Bindings inside the pattern borrow the child.
#[macro_export]
macro_rules! interned {
    ($value:pat) => {
        $crate::types::TypeId($crate::types::Node { value: $value, .. })
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! type_constructors {
    ($ty:ty $(, $extra:ident $(($value:path))?)*; $projection:ty, $project:expr) => {
        $crate::type_constructors!(@impl $ty, $projection, $project, Void, Bool, Int8, Int16, Int32, UInt8, UInt16, UInt32,
            Int128, UInt128, Float32, Float64, Opaque, Str $(, $extra $(($value))?)*);
    };
    (@impl $ty:ty, $projection:ty, $project:expr, $($atom:ident $(($value:path))?),*) => {
        impl $crate::types::Component for $ty {
            type Projection = $projection;

            fn project(&self) -> Self::Projection {
                ($project)(*self)
            }

            fn table() -> &'static $crate::types::TypeTable<Self, Self::Projection> {
                static TABLE: std::sync::LazyLock<$crate::types::TypeTable<$ty, $projection>> =
                    std::sync::LazyLock::new($crate::types::TypeTable::new);
                &TABLE
            }

            fn atom(&self) -> Option<&'static std::sync::OnceLock<$crate::types::Node<Self, Self::Projection>>> {
                // Built-in scalar types have fixed addresses without a table lookup.
                match *self {
                    $(Self::$atom $(($value))? => {
                        static NODE: std::sync::OnceLock<$crate::types::Node<$ty, $projection>> = std::sync::OnceLock::new();
                        Some(&NODE)
                    })*
                    _ => None,
                }
            }
        }

        impl $ty {
            pub fn intern(self) -> $crate::TypeId<Self, $projection> {
                $crate::TypeId::of(self)
            }

            pub fn struct_type(tag: &str) -> Self { Self::Struct($crate::NominalId::intern(tag)) }

            pub fn union_type(tag: &str) -> Self { Self::Union($crate::NominalId::intern(tag)) }

            pub fn is_aggregate(self) -> bool {
                matches!(self, Self::Struct(_) | Self::Union(_) | Self::Array(..))
            }

            pub fn record_name(self) -> Option<&'static str> {
                match self {
                    Self::Struct(id) | Self::Union(id) => Some(id.name()),
                    _ => None,
                }
            }

            pub fn struct_name(self) -> Option<&'static str> {
                match self {
                    Self::Struct(id) => Some(id.name()),
                    _ => None,
                }
            }

            pub fn union_name(self) -> Option<&'static str> {
                match self {
                    Self::Union(id) => Some(id.name()),
                    _ => None,
                }
            }

            /// Rebuild only a changed declarator. Use an explicit stack so
            /// substituting a deep pointer type does not recurse on the host.
            pub fn map_leaf(self, change: impl FnOnce(Self) -> Self) -> Self {
                let mut ty = self;
                let mut parents = Vec::new();
                while let Self::Pointer(child) | Self::Array(child, _) | Self::Slice(child) = ty {
                    parents.push(ty);
                    ty = child.get();
                }
                let new = change(ty);
                if new == ty { return self; }
                parents.into_iter().rev().fold(new, |child, parent| match parent {
                    Self::Pointer(_) => child.ptr(),
                    Self::Array(_, length) => child.array(length),
                    Self::Slice(_) => child.slice(),
                    _ => unreachable!("declarator constructor"),
                })
            }

            /// The parameter under a declarator's pointer, array and slice
            /// constructors. This also works for a rigid parameter on its own.
            pub fn element_parameter(mut self) -> Option<$crate::kernel::TypeParameterName> {
                loop {
                    match self {
                        Self::Pointer(child) | Self::Array(child, _) | Self::Slice(child) => {
                            self = child.get()
                        }
                        Self::Parameter(name) => return Some(name),
                        _ => return None,
                    }
                }
            }

            /// The type the stars and array bounds in a declarator modify.
            pub fn base_type(mut self) -> Self {
                while let Self::Pointer(t) | Self::Array(t, _) = self { self = t.get(); }
                self
            }

            /// Constructing a pointer requires no layout. The operation that
            /// reads an object or takes a step must know its size.
            pub fn ptr(self) -> Self { Self::Pointer(self.intern()) }

            /// The unsized type `[self]`. A Rust slice value has type
            /// `self.slice().ptr()`, so adding a further pointer is thin.
            pub fn slice(self) -> Self { Self::Slice(self.intern()) }

            pub fn is_slice_pointer(self) -> bool {
                matches!(self.pointee(), Some(Self::Slice(_) | Self::Str))
            }

            pub fn is_pointer(self) -> bool { matches!(self, Self::Pointer(_)) }

            pub fn is_object_pointer(self) -> bool {
                self.is_thin_pointer() && !self.is_function_pointer()
            }

            pub fn is_thin_pointer(self) -> bool {
                self.is_pointer() && !self.is_slice_pointer()
            }

            pub fn slice_element(self) -> Option<Self> {
                match self.pointee()? {
                    Self::Slice(element) => Some(element.get()),
                    Self::Str => Some(Self::UInt8),
                    _ => None,
                }
            }

            /// The data component of a wide pointer, as returned by `as_ptr`.
            pub fn slice_data_type(self) -> Self {
                self.slice_element().expect("wide pointer").ptr()
            }

            /// Widening a byte pointer always gives `[u8]`. A conversion to
            /// `str` requires a separate, explicit operation.
            pub fn widened(self) -> Option<Self> {
                self.pointee_type().map(|element| element.slice().ptr())
            }

            pub fn array(self, length: u32) -> Self { Self::Array(self.intern(), length) }

            /// The declared target, including void, functions and unsized types.
            pub fn pointee(self) -> Option<Self> {
                match self {
                    Self::Pointer(target) => Some(target.get()),
                    _ => None,
                }
            }

            /// The declared object type for an ordinary pointer access. Use
            /// `pointee` for the exact target, including void and unsized types.
            /// Resolving a record's layout is separate from obtaining its type.
            pub fn pointee_type(self) -> Option<Self> {
                self.pointee().filter(|ty| !matches!(ty,
                    Self::Void | Self::Opaque | Self::Function(_) | Self::Slice(_) | Self::Str
                ))
            }

            /// The result of one subscript. An array decays one level here.
            /// A pointer to the very same array selects the whole array.
            pub fn subscript_type(self) -> Option<Self> {
                self.array_element_type().or_else(|| self.pointee_type())
            }

            pub fn array_parts(self) -> Option<(Self, u32)> {
                match self {
                    Self::Array(element, length) => Some((element.get(), length)),
                    _ => None,
                }
            }

            pub fn array_element_type(self) -> Option<Self> {
                self.array_parts().map(|(element, _)| element)
            }

            pub fn array_length(self) -> Option<u32> {
                self.array_parts().map(|(_, length)| length)
            }

            /// Build the nested declaration in source order, outermost bound first.
            pub fn array_with_shape(self, shape: &[u32]) -> Self {
                shape.iter().rev().fold(self, |element, &n| element.array(n))
            }

            /// Recover dimensions only when the caller needs to walk a
            /// source index path. No array has a separate shape descriptor.
            pub fn array_shape(self) -> Option<Vec<u32>> {
                let (mut ty, length) = self.array_parts()?;
                let mut dimensions = vec![length];
                while let Some((element, n)) = ty.array_parts() {
                    dimensions.push(n);
                    ty = element;
                }
                Some(dimensions)
            }

            /// Peel contiguous array bounds but never enter a pointer. Layout
            /// and ownership inspect objects stored inline, so a field of
            /// type `struct node *links[2]` ends at the pointer cells.
            pub fn without_array_bounds(mut self) -> Self {
                while let Self::Array(element, _) = self {
                    self = element.get();
                }
                self
            }

            pub fn array_leaf_type(self) -> Option<Self> {
                Some(self.array_element_type()?.without_array_bounds())
            }

            /// The first subscript follows a pointer or an array. Further
            /// contiguous subscripts follow arrays only. In particular, T** must
            /// load a pointer before taking a second subscript.
            pub fn indexed_leaf_type(self) -> Option<Self> {
                Some(self.subscript_type()?.without_array_bounds())
            }

            /// Storage and row-major operations use the total number of
            /// innermost elements. A single subscript uses `array_parts`.
            pub fn flat_array_parts(self) -> Option<(Self, u32)> {
                let (mut ty, mut count) = self.array_parts()?;
                while let Some((element, n)) = ty.array_parts() {
                    count = count.checked_mul(n)?;
                    ty = element;
                }
                Some((ty, count))
            }

            pub fn is_function_pointer(self) -> bool {
                matches!(self.pointee(), Some(Self::Function(_)))
            }
        }
    };
}

type_constructors!(crate::kernel::ProgramType, Int64, UInt64; (), |_| ());

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn interning_compares_the_entire_node_on_a_hash_collision() {
        #[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
        struct Collision(u32);
        impl Hash for Collision {
            fn hash<H: Hasher>(&self, state: &mut H) {
                0u8.hash(state)
            }
        }
        static TABLE: LazyLock<TypeTable<Collision>> = LazyLock::new(TypeTable::new);
        let first = TABLE.intern(Collision(1));
        let second = TABLE.intern(Collision(2));
        assert_ne!(first, second);
        assert_eq!(first.cmp(&second), Ordering::Less);
        assert_eq!(TABLE.intern(Collision(1)), first);
        assert_eq!(TABLE.intern(Collision(2)), second);
    }
}
