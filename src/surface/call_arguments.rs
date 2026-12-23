//! A Surface application carries its written type arguments through the
//! same transformations as its value arguments. Binding and evaluation
//! inspect only the values. Substitution also instantiates the types.
use super::*;

#[derive(Clone, Debug, Default, Eq, PartialEq, Hash)]
pub struct CallArguments {
    /// Empty when the declaration's parameters are to be inferred.
    pub(super) types: Box<[ClickType]>,
    pub(super) values: Vec<SyntaxTerm>,
}

impl From<Vec<SyntaxTerm>> for CallArguments {
    fn from(values: Vec<SyntaxTerm>) -> Self {
        Self {
            types: Box::default(),
            values,
        }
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
        }
    }

    pub(super) fn try_map_values<E>(
        self,
        f: impl FnMut(SyntaxTerm) -> Result<SyntaxTerm, E>,
    ) -> Result<Self, E> {
        Ok(Self {
            types: self.types,
            values: self.values.into_iter().map(f).collect::<Result<_, _>>()?,
        })
    }
}
