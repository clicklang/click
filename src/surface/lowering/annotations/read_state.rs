//! The state a read stands at when its pointer starts from a bound array
//! name. A parameter bound to an argument from another state (`old(p)`
//! beside `p`) is read there in every written form: `p[0]`, `*p`, `p->x`
//! and a read through `let q = p + 1`. Where the parameters stand at
//! different states, a read whose pointer starts from none of them has no
//! state of its own and is refused.

use super::{SpecElaborationContext, SpecPoint};
use crate::kernel::ProgramExpression;
use crate::surface::{
    SpecArrayRef, SurfaceArray, SurfaceTerm,
    binders::{PersistentBinderMap, SurfaceBinder},
};

/// The refusal of a read, or of an argument its callee may read through,
/// beside arrays of different states. `name` is the pointer, if it is a name.
fn unplaced_read(name: Option<&str>) -> String {
    let pointer = name.map_or_else(|| "a pointer".to_string(), |name| format!("`{name}`"));
    format!(
        "the arrays here are given at different states, and {pointer} does not start from one \
         array parameter, so the state to read it in is not known; read through a parameter, as in \
         `p[i]` or `let q = p + 1`, or give every array at one state"
    )
}

/// Where the array a pointer starts from is bound, if it is known.
enum Origin<'a> {
    /// The state its name is bound at.
    Bound(SpecPoint),
    /// A name bound at no state of its own, or no single name.
    Unknown(Option<&'a str>),
}

impl SpecElaborationContext {
    /// The state a read through a pointer of `origin` stands at.
    fn read_point(&self, origin: Origin<'_>) -> Result<SpecPoint, String> {
        match origin {
            Origin::Bound(point) => Ok(point),
            Origin::Unknown(name) => {
                self.refuse_unplaced_read(name)?;
                Ok(self.current_point.clone())
            }
        }
    }

    /// Refuses a read, or an argument its callee may read through, that no
    /// array parameter places, where the parameters stand at different states.
    pub(super) fn refuse_unplaced_read(&self, name: Option<&str>) -> Result<(), String> {
        if self.arrays_at_different_states {
            return Err(unplaced_read(name));
        }
        Ok(())
    }

    /// Whether some array name is bound at a state of its own. Without one,
    /// every read stands at the current state and no pointer is walked.
    fn binds_array_points(&self) -> bool {
        !self.array_refs.is_empty()
            || !self.array_points.is_empty()
            || self
                .program_arrays
                .as_ref()
                .is_some_and(|(refs, points)| !refs.is_empty() || !points.is_empty())
    }

    pub(super) fn name_read_point(&self, name: &str) -> Result<SpecPoint, String> {
        self.read_point(self.name_origin(name))
    }

    pub(super) fn term_read_point(&self, pointer: &SurfaceTerm) -> Result<SpecPoint, String> {
        self.read_point(self.term_origin(pointer))
    }

    pub(super) fn program_read_point(
        &self,
        pointer: &ProgramExpression,
    ) -> Result<SpecPoint, String> {
        self.read_point(self.program_origin(pointer))
    }

    /// `let name = pointer`, where `name` was [shadowed](Self::shadow) here:
    /// `name` reads where `pointer` does.
    pub(super) fn bind_pointer_alias(
        &mut self,
        name: &SurfaceBinder,
        pointer: &SurfaceTerm,
        outer: &SpecElaborationContext,
    ) {
        if let Origin::Bound(point) = outer.term_origin(pointer) {
            self.array_points.insert(name.clone(), point);
        }
    }

    fn name_origin<'a>(&self, name: &'a str) -> Origin<'a> {
        Self::origin_among(name, &self.array_refs, &self.array_points)
    }

    /// Where `program::name` is bound: past the binders around it, one of
    /// which may reuse the name for a pointer of another state.
    fn program_name_origin<'a>(&self, name: &'a str) -> Origin<'a> {
        match &self.program_arrays {
            Some((refs, points)) => Self::origin_among(name, refs, points),
            None => self.name_origin(name),
        }
    }

    fn origin_among<'a>(
        name: &'a str,
        refs: &PersistentBinderMap<SpecArrayRef>,
        points: &PersistentBinderMap<SpecPoint>,
    ) -> Origin<'a> {
        let point = match refs.get(name) {
            Some(array_ref) => Some(&array_ref.point),
            None => points.get(name),
        };
        point.map_or(Origin::Unknown(Some(name)), |point| {
            Origin::Bound(point.clone())
        })
    }

    fn array_origin<'a>(&self, mut array: &'a SurfaceArray) -> Origin<'a> {
        loop {
            match array {
                SurfaceArray::Name(name) => return self.name_origin(name),
                SurfaceArray::Step { array: inner, .. } => array = inner,
                SurfaceArray::Pointer(pointer) => return self.term_origin(pointer),
                // These name their own state, and lowering reads them there.
                SurfaceArray::Old(_) | SurfaceArray::At { .. } => return Origin::Unknown(None),
            }
        }
    }

    fn term_origin<'a>(&self, mut term: &'a SurfaceTerm) -> Origin<'a> {
        if !self.binds_array_points() {
            return Origin::Unknown(None);
        }
        loop {
            term = match term {
                SurfaceTerm::Name { name, .. } => return self.name_origin(name),
                SurfaceTerm::ProgramBinding { name, .. } => return self.program_name_origin(name),
                SurfaceTerm::Program { expression } | SurfaceTerm::Field { read: expression } => {
                    return self.program_origin(expression);
                }
                SurfaceTerm::Element { array, .. } => return self.array_origin(array),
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
                SurfaceTerm::NativeIf {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    return match (self.term_origin(then_branch), self.term_origin(else_branch)) {
                        (Origin::Bound(left), Origin::Bound(right)) if left == right => {
                            Origin::Bound(left)
                        }
                        _ => Origin::Unknown(None),
                    };
                }
                _ => return Origin::Unknown(None),
            }
        }
    }

    fn program_origin<'a>(&self, mut expression: &'a ProgramExpression) -> Origin<'a> {
        if !self.binds_array_points() {
            return Origin::Unknown(None);
        }
        loop {
            expression = match expression {
                ProgramExpression::Variable(name) => {
                    return name
                        .named()
                        .map_or(Origin::Unknown(None), |name| self.name_origin(name));
                }
                ProgramExpression::PointerOffsetBytes { pointer, .. }
                | ProgramExpression::Subobject { pointer, .. }
                | ProgramExpression::TypedLoad { pointer, .. }
                | ProgramExpression::Load(pointer)
                | ProgramExpression::AddressOf(pointer)
                | ProgramExpression::Add(pointer, _)
                | ProgramExpression::Subtract(pointer, _)
                | ProgramExpression::Index(pointer, _) => pointer,
                ProgramExpression::Cast { expression, .. } => expression,
                _ => return Origin::Unknown(None),
            }
        }
    }
}
