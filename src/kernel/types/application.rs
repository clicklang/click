//! A nominal key in a declaration environment. Resolving this key selects
//! a definition. A spelling or application key alone cannot type a term.
use super::intern::{Interned, Key, Pool};
use crate::kernel::AlgebraicValueType;
use std::sync::{LazyLock, Mutex};

#[derive(Eq, PartialEq, Hash, Ord, PartialOrd)]
struct Application {
    name: String,
    arguments: Vec<AlgebraicValueType>,
}

impl Key for Application {
    fn pool() -> &'static Mutex<Pool<Self>> {
        static POOL: LazyLock<Mutex<Pool<Application>>> = LazyLock::new(Mutex::default);
        &POOL
    }
}

#[derive(Clone, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct TypeApplication(Interned<Application>);

impl TypeApplication {
    pub fn new(name: String, arguments: Vec<AlgebraicValueType>) -> Self {
        crate::instrumentation::record_deterministic_work(name.len() + arguments.len());
        Self(Interned::new(Application { name, arguments }))
    }

    pub fn name(&self) -> &str {
        &self.0.name
    }

    pub fn arguments(&self) -> &[AlgebraicValueType] {
        &self.0.arguments
    }
}

impl std::fmt::Debug for TypeApplication {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Algebraic")
            .field("name", &self.name())
            .field("arguments", &self.arguments())
            .finish()
    }
}

impl AlgebraicValueType {
    pub fn application(name: String, arguments: Vec<Self>) -> Self {
        Self::Application(TypeApplication::new(name, arguments))
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/types/application.rs");
}
