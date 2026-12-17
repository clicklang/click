//! Temporary mutable borrows consumed by a single call.
use super::*;

pub(super) struct CallBorrow {
    reference: a::LocalId,
    position: usize,
}

impl CallBorrow {
    pub(super) fn find(
        block: &u::BlockData,
        call: &a::Call,
        operation: &str,
        missing: &str,
    ) -> Result<(Self, a::Place), String> {
        let reference = match call.args.as_slice() {
            [a::Operand::Move(place)] => place.as_local(),
            _ => None,
        }
        .ok_or_else(|| unsupported(&format!("{operation} operand")))?;
        for (position, statement) in block.statements.iter().enumerate() {
            if let u::StatementKind::Assign(
                target,
                a::Rvalue::Ref {
                    place,
                    kind: a::BorrowKind::Mut | a::BorrowKind::TwoPhaseMut,
                    ..
                },
            ) = &statement.kind
                && target.as_local() == Some(reference)
            {
                return Ok((
                    Self {
                        reference,
                        position,
                    },
                    place.clone(),
                ));
            }
        }
        Err(unsupported(missing))
    }

    fn mentions(&self, item: &impl AstVisitable) -> bool {
        let mut found = false;
        item.dyn_visit(|local: &a::LocalId| found |= *local == self.reference);
        found
    }

    fn storage(&self, statement: &u::Statement) -> bool {
        matches!(statement.kind, u::StatementKind::StorageLive(l) | u::StatementKind::StorageDead(l) if l == self.reference)
    }

    // Check only after the caller has decided to replace the call.
    pub(super) fn remove<'a>(
        self,
        current: &'a mut u::ExprBody,
        index: usize,
        used_elsewhere: &str,
    ) -> Result<&'a mut u::BlockData, String> {
        for (other_index, other) in current.body.iter().enumerate() {
            for (position, statement) in other.statements.iter().enumerate() {
                if (other_index, position) == (index, self.position) || self.storage(statement) {
                    continue;
                }
                if self.mentions(statement) {
                    return Err(unsupported(used_elsewhere));
                }
            }
            if other_index != index && self.mentions(&other.terminator) {
                return Err(unsupported(used_elsewhere));
            }
        }
        current.locals.locals[self.reference].ty = a::Ty::mk_unit();
        let id = u::BlockId::from_usize(index);
        current.body[id].statements.remove(self.position);
        for other in current.body.iter_mut() {
            other
                .statements
                .retain(|statement| !self.storage(statement));
        }
        Ok(&mut current.body[id])
    }
}
