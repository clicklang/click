//! Read kinds that preservation compares, and the resource field a
//! preservation goal selected.
use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(in crate::kernel) enum ReadType {
    Pointer(ProgramType),
    Abstract,
    Boolean,
    IntegerAddress,
    Integer(MachineIntegerType),
}

impl ReadType {
    /// The read's kind as a refusal names it.
    pub(in crate::kernel) fn describe(self) -> &'static str {
        match self {
            Self::Pointer(_) => "pointer",
            Self::Abstract => "abstract",
            Self::Boolean => "bool",
            Self::IntegerAddress => "integer address",
            Self::Integer(format) => format.name(),
        }
    }

    pub(in crate::kernel) fn bytes(self) -> u32 {
        match self {
            Self::Pointer(_) | Self::IntegerAddress => C_POINTER_BYTE_WIDTH,
            Self::Abstract => ABSTRACT_VALUE_WIDTH,
            Self::Boolean => 1,
            Self::Integer(format) => format.program_type().byte_width(),
        }
    }
}

/// A selected field, supplied by the resource-field evaluator. No ambient
/// resource or field search is needed to apply the preservation primitive.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FieldSelection {
    pub(crate) identity: InstanceId,
    pub(crate) index: usize,
}
thread_local! {
    static FIELD_SELECTION: std::cell::RefCell<Option<Result<Option<FieldSelection>, ()>>> = const { std::cell::RefCell::new(None) };
}

pub struct FieldScope(Option<Result<Option<FieldSelection>, ()>>);
impl FieldScope {
    pub fn enter() -> Self {
        Self(FIELD_SELECTION.with(|slot| slot.replace(Some(Ok(None)))))
    }
    pub fn selected(&self) -> Result<Option<FieldSelection>, &'static str> {
        FIELD_SELECTION.with(|slot| *slot.borrow().as_ref().unwrap())
            .map_err(|_| "preserve must select one resource field; split compound observations into explicit links")
    }
}
impl Drop for FieldScope {
    fn drop(&mut self) {
        FIELD_SELECTION.with(|slot| *slot.borrow_mut() = self.0.take());
    }
}
pub fn record_field(instance: &ResourceInstance, index: usize) {
    FIELD_SELECTION.with(|slot| {
        let mut slot = slot.borrow_mut();
        let Some(selection) = slot.as_mut() else {
            return;
        };
        crate::instrumentation::record_deterministic_work(1);
        let current = FieldSelection {
            identity: instance.identity(),
            index,
        };
        match selection {
            Ok(None) => *selection = Ok(Some(current)),
            Ok(Some(previous)) if previous == &current => {}
            _ => *selection = Err(()),
        }
    });
}
