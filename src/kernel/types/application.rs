//! A nominal key in a declaration environment. Resolving this key selects
//! a definition. A spelling or application key alone cannot type a term.
use super::ProgramType;
use super::intern::{Interned, Key, Pool};
use crate::kernel::{ProgramValue, Variable};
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

    /// Display at the program boundary only. Distinct arguments may have
    /// the same source spelling, for example arrays of different lengths.
    pub(super) fn instance_spelling(&self) -> String {
        fn argument_name(argument: &AlgebraicValueType) -> String {
            match argument {
                AlgebraicValueType::Application(app) => app.instance_spelling(),
                AlgebraicValueType::Parameter(name) => format!("[rigid {name}]"),
                AlgebraicValueType::Integer => "Integer".to_string(),
                AlgebraicValueType::Program(interface_type) => {
                    interface_type.declaration_spelling()
                }
                AlgebraicValueType::ObjectPointer(interface_type, class) => {
                    format!("{interface_type:?} [{class:?}]")
                }
            }
        }
        if self.arguments().is_empty() {
            return self.name().to_owned();
        }
        format!(
            "{}<{}>",
            self.name(),
            self.arguments()
                .iter()
                .map(argument_name)
                .collect::<Vec<_>>()
                .join(", ")
        )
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

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum AlgebraicValueType {
    Parameter(String),
    Program(ProgramType),
    /// A pointer payload with a checked original object-class guarantee.
    /// Null is allowed; a destination cast alone does not establish the class.
    ObjectPointer(ProgramType, crate::kernel::effective_type::CAccessClass),
    Integer,
    Application(TypeApplication),
}

impl AlgebraicValueType {
    pub(crate) fn object_class(&self) -> Option<crate::kernel::effective_type::CAccessClass> {
        match self {
            Self::ObjectPointer(_, class) => Some(class.clone()),
            _ => None,
        }
    }

    pub fn accepts_program_value(&self, value: &ProgramValue) -> bool {
        match self {
            Self::Program(ty) => *ty == value.program_type(),
            Self::ObjectPointer(ty, class) => {
                matches!(value, ProgramValue::Pointer(pointer) if pointer.program_type() == *ty
                    && pointer.supports_object_class(class))
            }
            _ => false,
        }
    }

    pub(crate) fn symbolic_program_value(&self, variable: Variable) -> Option<ProgramValue> {
        let ty = match self {
            Self::Program(ty) | Self::ObjectPointer(ty, _) => *ty,
            _ => return None,
        };
        Some(
            crate::kernel::symbolic_call_result(ty, variable)
                .with_pointer_object_class(self.object_class()),
        )
    }
    pub fn application(name: String, arguments: Vec<Self>) -> Self {
        Self::Application(TypeApplication::new(name, arguments))
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/types/application.rs");
}
