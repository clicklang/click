//! Move the old value of a projected place through a local before
//! destruction. The subsequent assignment overwrites the moved-out place.
use super::*;

impl Adapter<'_> {
    /// `body` with each drop of a box or enum in a projected
    /// place moved through a fresh local, or `None` when it has none.
    pub(super) fn box_place_drop_body(&self, body: &u::ExprBody) -> Option<u::ExprBody> {
        let projected = |terminator: &u::Terminator| {
            matches!(&terminator.kind, u::TerminatorKind::Drop { place, .. }
                if place.as_local().is_none()
                    && matches!(self.ty(&place.ty), Ok(Type::Box { .. } | Type::Enum { .. } | Type::Collection { .. })))
        };
        if !body.body.iter().any(|block| projected(&block.terminator)) {
            return None;
        }
        let mut body = body.clone();
        for block in body.body.iter_mut() {
            if !projected(&block.terminator) {
                continue;
            }
            let u::TerminatorKind::Drop { place, .. } = &mut block.terminator.kind else {
                unreachable!()
            };
            let local = push_local(
                &mut body.locals,
                None,
                block.terminator.span,
                place.ty.clone(),
            );
            let moved = std::mem::replace(place, a::Place::new(local, place.ty.clone()));
            block.statements.push(u::Statement::new(
                block.terminator.span,
                u::StatementKind::Assign(
                    a::Place::new(local, moved.ty.clone()),
                    a::Rvalue::Use(a::Operand::Move(moved), a::WithRetag::No),
                ),
            ));
        }
        Some(body)
    }
}
