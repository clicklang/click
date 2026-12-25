//! A Surface application carries its written type arguments through the
//! same transformations as its value arguments. Binding and evaluation
//! inspect only the values. Substitution also instantiates the types.
use super::*;

#[derive(Clone, Debug, Default)]
pub struct CallArguments {
    /// Empty when the declaration's parameters are to be inferred.
    pub(super) types: Box<[ClickType]>,
    pub(super) values: Vec<SyntaxTerm>,
    /// The positions whose `IntegerContext` comes from the parameter's
    /// type, not from a written `(value : Integer)`. Printing leaves the
    /// annotation out there, and parsing the printed call restores it. The
    /// record belongs to the call: a value substituted out of it prints its
    /// type. It is a spelling only, so equality and hashing ignore it.
    integer_positions: Box<[usize]>,
}

impl PartialEq for CallArguments {
    fn eq(&self, other: &Self) -> bool {
        self.types == other.types && self.values == other.values
    }
}

impl Eq for CallArguments {}

impl std::hash::Hash for CallArguments {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.types.hash(state);
        self.values.hash(state);
    }
}

impl From<Vec<SyntaxTerm>> for CallArguments {
    fn from(values: Vec<SyntaxTerm>) -> Self {
        Self::typed(Box::default(), values)
    }
}

impl std::ops::Deref for CallArguments {
    type Target = [SyntaxTerm];

    fn deref(&self) -> &Self::Target {
        &self.values
    }
}

impl std::ops::DerefMut for CallArguments {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.values
    }
}

impl<'a> IntoIterator for &'a CallArguments {
    type Item = &'a SyntaxTerm;
    type IntoIter = std::slice::Iter<'a, SyntaxTerm>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a> IntoIterator for &'a mut CallArguments {
    type Item = &'a mut SyntaxTerm;
    type IntoIter = std::slice::IterMut<'a, SyntaxTerm>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl CallArguments {
    pub(super) fn typed(types: Box<[ClickType]>, values: Vec<SyntaxTerm>) -> Self {
        Self {
            types,
            values,
            integer_positions: Box::default(),
        }
    }

    /// Record, in ascending order, the arguments the parser typed `Integer`
    /// from their parameters.
    pub(super) fn with_integer_positions(mut self, positions: Vec<usize>) -> Self {
        debug_assert!(positions.is_sorted());
        self.integer_positions = positions.into();
        self
    }

    /// Each argument as the call writes it.
    pub(super) fn spellings(&self) -> impl Iterator<Item = String> + '_ {
        let mut inferred = self.integer_positions.iter().peekable();
        self.values.iter().enumerate().map(move |(index, value)| {
            let value = match value {
                SyntaxTerm::IntegerContext(inner) if inferred.next_if_eq(&&index).is_some() => {
                    inner
                }
                value => {
                    inferred.next_if_eq(&&index);
                    value
                }
            };
            diagnostics::describe_contract_expression(value)
        })
    }

    pub(super) fn type_suffix(&self) -> String {
        if self.types.is_empty() {
            return String::new();
        }
        format!(
            "<{}>",
            self.types
                .iter()
                .map(diagnostics::describe_let_type)
                .collect::<Vec<_>>()
                .join(", ")
        )
    }

    pub(super) fn as_slice(&self) -> &[SyntaxTerm] {
        &self.values
    }

    pub(super) fn with_values(&self, values: Vec<SyntaxTerm>) -> Self {
        Self {
            types: self.types.clone(),
            values,
            integer_positions: self.integer_positions.clone(),
        }
    }

    pub(super) fn try_map_values<E>(
        self,
        f: impl FnMut(SyntaxTerm) -> Result<SyntaxTerm, E>,
    ) -> Result<Self, E> {
        Ok(Self {
            types: self.types,
            values: self.values.into_iter().map(f).collect::<Result<_, _>>()?,
            integer_positions: self.integer_positions,
        })
    }
}
