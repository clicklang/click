//! The state a read stands at when its pointer starts from a bound array
//! name. A parameter bound to an argument from another state (`old(p)`
//! beside `p`) is read there in every written form: `p[0]`, `*p`, `p->x`
//! and a read through `let q = p + 1`.

use super::{SpecElaborationContext, SpecPoint};
use crate::kernel::{BindingName, ProgramExpression};
use crate::surface::{SurfaceArray, SurfaceTerm, binders::SurfaceBinder};

/// The name whose array a pointer moves within, or whose array holds the
/// pointer it was loaded from.
#[derive(Clone, Copy)]
pub(super) enum PointerRoot<'a> {
    Written(&'a str),
    Program(&'a BindingName),
}

impl SpecElaborationContext {
    /// Where a read through a pointer that starts from `root` stands: the
    /// state the array of that name is bound at, or the current one.
    pub(super) fn read_point(&self, root: Option<PointerRoot<'_>>) -> SpecPoint {
        root.and_then(|root| self.bound_array_point(root))
            .unwrap_or_else(|| self.current_point.clone())
    }

    fn bound_array_point(&self, root: PointerRoot<'_>) -> Option<SpecPoint> {
        let name = match root {
            PointerRoot::Written(name) => name,
            PointerRoot::Program(name) => name.named()?,
        };
        match self.array_refs.get(name) {
            Some(array_ref) => Some(array_ref.point.clone()),
            None => self.array_points.get(name).cloned(),
        }
    }

    /// Whether some array name is bound at a state of its own. Without one,
    /// every read stands at the current state and no pointer is walked.
    fn binds_array_points(&self) -> bool {
        !self.array_refs.is_empty() || !self.array_points.is_empty()
    }

    pub(super) fn term_read_point(&self, pointer: &SurfaceTerm) -> SpecPoint {
        self.read_point(
            self.binds_array_points()
                .then(|| term_root(pointer))
                .flatten(),
        )
    }

    pub(super) fn program_read_point(&self, pointer: &ProgramExpression) -> SpecPoint {
        self.read_point(
            self.binds_array_points()
                .then(|| program_root(pointer))
                .flatten(),
        )
    }

    /// `let name = pointer`, where `name` was [shadowed](Self::shadow) here:
    /// `name` reads where `pointer` does.
    pub(super) fn bind_pointer_alias(
        &mut self,
        name: &SurfaceBinder,
        pointer: &SurfaceTerm,
        outer: &SpecElaborationContext,
    ) {
        if outer.binds_array_points()
            && let Some(point) = term_root(pointer).and_then(|root| outer.bound_array_point(root))
        {
            self.array_points.insert(name.clone(), point);
        }
    }
}

fn array_root(mut array: &SurfaceArray) -> Option<PointerRoot<'_>> {
    loop {
        match array {
            SurfaceArray::Name(name) => return Some(PointerRoot::Written(name)),
            SurfaceArray::Step { array: inner, .. } => array = inner,
            SurfaceArray::Pointer(pointer) => return term_root(pointer),
            // These name their own state, and lowering reads them there.
            SurfaceArray::Old(_) | SurfaceArray::At { .. } => return None,
        }
    }
}

fn term_root(mut term: &SurfaceTerm) -> Option<PointerRoot<'_>> {
    loop {
        term = match term {
            SurfaceTerm::Name { name, .. } | SurfaceTerm::ProgramBinding { name, .. } => {
                return Some(PointerRoot::Written(name));
            }
            SurfaceTerm::Program { expression } | SurfaceTerm::Field { read: expression } => {
                return program_root(expression);
            }
            SurfaceTerm::Element { array, .. } => return array_root(array),
            SurfaceTerm::PointerStep { pointer, .. }
            | SurfaceTerm::PointerOffsetBytes { pointer, .. }
            | SurfaceTerm::Subobject { pointer, .. }
            | SurfaceTerm::Read { pointer, .. }
            | SurfaceTerm::Dereference { pointer, .. } => pointer,
            SurfaceTerm::Cast { operand, .. }
            | SurfaceTerm::MachineContext { operand, .. }
            | SurfaceTerm::AddressOf { operand, .. } => operand,
            SurfaceTerm::StateField { base, .. }
            | SurfaceTerm::FieldElement { base, .. }
            | SurfaceTerm::MultiIndex { base, .. } => base,
            _ => return None,
        }
    }
}

fn program_root(mut expression: &ProgramExpression) -> Option<PointerRoot<'_>> {
    loop {
        expression = match expression {
            ProgramExpression::Variable(name) => return Some(PointerRoot::Program(name)),
            ProgramExpression::PointerOffsetBytes { pointer, .. }
            | ProgramExpression::Subobject { pointer, .. }
            | ProgramExpression::TypedLoad { pointer, .. }
            | ProgramExpression::Load(pointer)
            | ProgramExpression::AddressOf(pointer)
            | ProgramExpression::Add(pointer, _)
            | ProgramExpression::Subtract(pointer, _)
            | ProgramExpression::Index(pointer, _) => pointer,
            ProgramExpression::Cast { expression, .. } => expression,
            _ => return None,
        }
    }
}
