//! Shared iterator reference origins, typed Option dispatch and checked CFG splitting.
use super::*;
mod borrowing;
pub(super) use borrowing::BorrowedProtocolCall;
pub(super) fn path(name: &a::Name, expected: &[&str]) -> bool {
    name.name.len() == expected.len()
        && name.name.iter().zip(expected).all(|(part, expected)| matches!(part, a::PathElem::Ident(actual, d) if actual == expected && *d == a::Disambiguator::ZERO))
}

pub(super) fn iterator_method(
    tr: &a::TraitDecl,
    trait_id: a::TraitDeclId,
    imp: &a::TraitImpl,
    item: a::TraitMethodId,
    method: &str,
    callee: &a::FunDecl,
) -> bool {
    !tr.item_meta.is_local
        && !imp.item_meta.is_local
        && !imp.is_unsafe
        && !imp.is_negative
        && matches!(imp.src, a::TraitImplSource::Normal)
        && imp.impl_trait.id == trait_id
        && tr
            .methods
            .get(item)
            .is_some_and(|m| m.skip_binder.name.0 == method)
        && imp
            .methods
            .get(item)
            .is_some_and(|m| m.skip_binder.id == callee.def_id)
}

pub(super) fn variable(ty: &a::Ty) -> bool {
    bound_type(ty, 0, 0)
}

pub(super) fn bound_type(ty: &a::Ty, binder: usize, slot: usize) -> bool {
    matches!(ty.kind(), a::TyKind::TypeVar(a::DeBruijnVar::Bound(depth, id)) if depth.index == binder && id.index() == slot)
}
impl Adapter<'_> {
    pub(super) fn opaque_argument<'t>(
        &self,
        ty: &'t a::Ty,
        regions: usize,
    ) -> Option<(&a::TypeDecl, &'t a::Ty)> {
        let a::TyKind::Adt(r) = ty.kind() else {
            return None;
        };
        let decl = self.krate.type_decls.get(r.id)?;
        if decl.item_meta.is_local
            || !matches!(decl.src, a::TypeSource::Normal)
            || !matches!(decl.kind, a::TypeDeclKind::Opaque)
            || decl.generics.regions.len() != regions
            || r.generics.regions.len() != regions
            || decl.generics.types.len() != 1
            || r.generics.types.len() != 1
            || !decl.generics.const_generics.is_empty()
            || !r.generics.const_generics.is_empty()
        {
            return None;
        }
        Some((decl, &r.generics.types[0]))
    }

    fn protocol_reference(&self, ty: &a::Ty) -> Option<bool> {
        match ty.kind() {
            a::TyKind::Ref(_, p, kind)
                if self.protocol_type(p) || self.protocol_reference(p).is_some() =>
            {
                Some(*kind == a::RefKind::Mut)
            }
            _ => None,
        }
    }
    fn protocol_type(&self, ty: &a::Ty) -> bool {
        self.chunk_type(ty)
            || self.shared_iterator_element(ty, false).is_some()
            || self.range_element(ty, false).is_some()
            || self.enumerate_element(ty).is_some()
    }
    pub(super) fn protocol_option(&self, ty: &a::Ty) -> bool {
        self.chunk_option_type(ty)
            || self.shared_option_element(ty, false).is_some()
            || self.enumerate_option_element(ty).is_some()
    }
}
pub(super) fn bindings(
    adapter: &Adapter<'_>,
    body: &u::ExprBody,
) -> Result<
    (
        BTreeMap<a::LocalId, a::LocalId>,
        BTreeMap<a::LocalId, a::LocalId>,
    ),
    String,
> {
    let mut references = BTreeMap::new();
    let mut discriminants = BTreeMap::new();
    for statement in body.body.iter().flat_map(|block| &block.statements) {
        let u::StatementKind::Assign(target, value) = &statement.kind else {
            continue;
        };
        if let Some(mutable) = adapter.protocol_reference(&target.ty) {
            let a::PlaceKind::Local(target) = target.kind else {
                return Err(unsupported("partial iterator reference"));
            };
            let source = match value {
                a::Rvalue::Ref {
                    place,
                    kind,
                    ptr_metadata,
                } => {
                    let a::TyKind::Ref(_, pointee, _) = body.locals.locals[target].ty.kind() else {
                        unreachable!()
                    };
                    if adapter.ty(pointee)? != adapter.ty(&place.ty)? {
                        return Err(unsupported("iterator reference pointee type"));
                    }
                    if !ptr_metadata.ty().is_unit()
                        || !matches!(
                            kind,
                            a::BorrowKind::Shared | a::BorrowKind::Mut | a::BorrowKind::TwoPhaseMut
                        )
                        || mutable
                            != matches!(kind, a::BorrowKind::Mut | a::BorrowKind::TwoPhaseMut)
                    {
                        return Err(unsupported("iterator reference mutability/metadata"));
                    }
                    match &place.kind {
                        a::PlaceKind::Local(id)
                            if adapter.protocol_type(&place.ty)
                                || adapter.protocol_reference(&place.ty).is_some() =>
                        {
                            *id
                        }
                        a::PlaceKind::Projection(base, a::ProjectionElem::Deref)
                            if (adapter.protocol_type(&place.ty)
                                || adapter.protocol_reference(&place.ty).is_some())
                                && adapter
                                    .protocol_reference(&base.ty)
                                    .is_some_and(|source| !mutable || source) =>
                        {
                            local(base)?
                        }
                        _ => return Err(unsupported("iterator reference origin")),
                    }
                }
                a::Rvalue::Use(operand @ (a::Operand::Move(_) | a::Operand::Copy(_)), _)
                    if (!mutable || matches!(operand, a::Operand::Move(_)))
                        && adapter.protocol_reference(operand.ty()) == Some(mutable)
                        && adapter.ty(operand.ty())?
                            == adapter.ty(&body.locals.locals[target].ty)? =>
                {
                    local(operand_place(operand)?)?
                }
                _ => return Err(unsupported("iterator reference assignment")),
            };
            if references.insert(target, source).is_some() {
                return Err(unsupported("reassigned iterator reference"));
            }
        }
        if let a::Rvalue::Discriminant(option) = value
            && (adapter.protocol_option(&option.ty)
                || adapter.option_box_payload(&option.ty).is_some())
        {
            if !matches!(
                target.ty.kind(),
                a::TyKind::Scalar(a::ScalarTy::Integer(a::IntegerTy::Signed(a::IntTy::Isize)))
            ) {
                return Err(unsupported("iterator option discriminant type"));
            }
            if discriminants
                .insert(local(target)?, local(option)?)
                .is_some()
            {
                return Err(unsupported("reassigned iterator discriminant"));
            }
        }
    }
    for block in &body.body {
        if let Some(BorrowedProtocolCall::Into { target, source }) =
            adapter.borrowed_protocol_call(&block.terminator)?
            && references.insert(target, source).is_some()
        {
            return Err(unsupported("reassigned iterator reference"));
        }
    }
    // Resolve each alias path once. Subsequent method calls use its root
    // directly, including long source reborrow chains.
    let mut roots = BTreeMap::new();
    for &start in references.keys() {
        let mut current = start;
        let mut pending = Vec::new();
        let mut seen = BTreeSet::new();
        while let Some(&next) = references.get(&current) {
            if let Some(&root) = roots.get(&current) {
                current = root;
                break;
            }
            if !seen.insert(current) {
                return Err(unsupported("cyclic iterator reference"));
            }
            pending.push(current);
            current = next;
        }
        for reference in pending {
            roots.insert(reference, current);
        }
    }
    Ok((roots, discriminants))
}
pub(super) fn local(place: &a::Place) -> Result<a::LocalId, String> {
    match place.kind {
        a::PlaceKind::Local(id) => Ok(id),
        _ => Err(unsupported("iterator protocol requires complete locals")),
    }
}
pub(super) fn operand_place(op: &a::Operand) -> Result<&a::Place, String> {
    match op {
        a::Operand::Copy(p) | a::Operand::Move(p) => Ok(p),
        _ => Err(unsupported("iterator protocol operand")),
    }
}
impl BodyAdapter<'_, '_> {
    pub(super) fn iterator_root(&self, place: &a::Place) -> Result<MirLocalId, String> {
        let mut id = local(place)?;
        let mut seen = BTreeSet::new();
        while let Some(source) = self.iterator_refs.get(&id) {
            if !seen.insert(id) {
                return Err(unsupported("cyclic iterator reference"));
            }
            id = *source;
        }
        let entry = self
            .body
            .locals
            .locals
            .get(id)
            .ok_or_else(|| unsupported("iterator reference root"))?;
        if !self.adapter.protocol_type(&entry.ty) {
            return Err(unsupported("iterator reference root type"));
        }
        self.local(id)
    }
    /// Whether the option local `option` is `Some`.
    fn option_tag(&self, option: a::LocalId) -> Result<E, String> {
        let ty = &self.body.locals.locals[option].ty;
        let name = self.local(option)?;
        Ok(if let Type::OptionBox { .. } = self.adapter.ty(ty)? {
            E::Binary {
                operator: "ne".into(),
                left_type: self.adapter.ty(ty)?,
                right_type: self.adapter.ty(ty)?,
                left: Box::new(E::Local { name }),
                right: Box::new(E::NoneBox),
            }
        } else if self.adapter.shared_option_element(ty, false).is_some()
            || self.adapter.enumerate_option_element(ty).is_some()
        {
            E::SharedArrayOptionTag { option: name }
        } else {
            E::ChunkOptionTag { option: name }
        })
    }
    pub(super) fn iterator_statement(
        &self,
        statement: &u::Statement,
    ) -> Result<Option<Option<S>>, String> {
        match &statement.kind {
            u::StatementKind::Assign(target, _)
                if self.adapter.protocol_reference(&target.ty).is_some() =>
            {
                Ok(Some(None))
            }
            u::StatementKind::Assign(target, a::Rvalue::Discriminant(option))
                if self.adapter.protocol_option(&option.ty)
                    || self.adapter.option_box_payload(&option.ty).is_some() =>
            {
                Ok(Some(Some(S::Assign {
                    target: self.place(target)?,
                    value: self.option_tag(local(option)?)?,
                })))
            }
            u::StatementKind::Assign(target, value) if self.adapter.protocol_type(&target.ty) => {
                let a::Rvalue::Use(a::Operand::Move(source), _) = value else {
                    return Err(unsupported("iterator requires a complete move"));
                };
                if !self.adapter.protocol_type(&source.ty) {
                    return Err(unsupported("iterator move type"));
                }
                if self.adapter.ty(&source.ty)? != self.adapter.ty(&target.ty)? {
                    return Err(unsupported("iterator move element type"));
                }
                let target_name = self.local(local(target)?)?;
                let source_name = self.local(local(source)?)?;
                if self.adapter.enumerate_element(&target.ty).is_some() {
                    return Ok(Some(Some(S::EnumerateMove {
                        target: target_name,
                        source: source_name,
                    })));
                }
                Ok(Some(Some(
                    if self
                        .adapter
                        .shared_iterator_element(&target.ty, false)
                        .is_some()
                    {
                        S::SharedArrayMove {
                            target: target_name,
                            source: source_name,
                        }
                    } else {
                        S::ChunkMove {
                            target: target_name,
                            source: source_name,
                        }
                    },
                )))
            }
            u::StatementKind::StorageDead(id) if self.iterator_refs.contains_key(id) => {
                Ok(Some(None))
            }
            _ => Ok(None),
        }
    }
    pub(super) fn iterator_projection(&self, place: &a::Place) -> Result<Option<E>, String> {
        if let a::PlaceKind::Projection(base, a::ProjectionElem::Field(Some(variant), field)) =
            &place.kind
            && self.adapter.protocol_option(&base.ty)
        {
            let shared_element = self.adapter.shared_option_element(&base.ty, false);
            let enumerated = self.adapter.enumerate_option_element(&base.ty);
            let valid_payload = if let Some(element) = shared_element {
                matches!(place.ty.kind(), a::TyKind::Ref(_, p, a::RefKind::Shared) if p == element)
            } else if let Some(element) = enumerated {
                // An enumeration's `(index, &x)`, a tuple value whose
                // components a `TupleField` reads.
                self.adapter.ty(&place.ty)?
                    == Type::Tuple {
                        components: vec![
                            Type::Usize,
                            Type::Reference {
                                mutable: false,
                                pointee: Box::new(self.adapter.ty(element)?),
                            },
                        ],
                    }
            } else {
                matches!(place.ty.kind(), a::TyKind::Ref(_, p, a::RefKind::Shared) if byte_slice(p))
            };
            if variant.index() != 1 || field.index() != 0 || !valid_payload {
                return Err(unsupported("iterator Option projection"));
            }
            let option = self.local(local(base)?)?;
            return Ok(Some(if shared_element.is_some() || enumerated.is_some() {
                E::SharedArrayOptionElement { option }
            } else {
                E::ChunkOptionSlice { option }
            }));
        }
        Ok(None)
    }
    pub(super) fn iterator_switch(&self, t: &u::Terminator) -> Result<Option<T>, String> {
        let u::TerminatorKind::Switch { data, branches } = &t.kind else {
            return Ok(None);
        };
        let a::SwitchScrutinee::Value(value) = &data.scrutinee else {
            return Ok(None);
        };
        let place = operand_place(value)?;
        let a::PlaceKind::Local(id) = place.kind else {
            return Ok(None);
        };
        let Some(option) = self.iterator_discriminants.get(&id) else {
            return Ok(None);
        };
        let mut targets = [None, None];
        for (constant, branch) in &data.branches {
            let a::ConstantExprKind::Integer(a::IntegerValue::Signed(a::IntTy::Isize, tag)) =
                constant.kind()
            else {
                return Err(unsupported("iterator discriminant branch type"));
            };
            let tag =
                usize::try_from(*tag).map_err(|_| unsupported("iterator discriminant branch"))?;
            if tag > 1
                || targets[tag]
                    .replace(
                        branches
                            .get(*branch)
                            .ok_or_else(|| unsupported("iterator Option branch target"))?
                            .index(),
                    )
                    .is_some()
            {
                return Err(unsupported("iterator discriminant branch"));
            }
        }
        if data.branches.len() != 2
            || !data
                .fallback
                .and_then(|fallback| branches.get(fallback))
                .and_then(|target| self.body.body.get(*target))
                .is_some_and(|block| {
                    matches!(block.terminator.kind, u::TerminatorKind::UndefinedBehavior)
                })
        {
            return Err(unsupported("iterator Option dispatch"));
        }
        Ok(Some(T::If {
            condition: self.option_tag(*option)?,
            then_target: targets[1].ok_or_else(|| unsupported("missing Some branch"))?,
            else_target: targets[0].ok_or_else(|| unsupported("missing None branch"))?,
        }))
    }
}
/// Split the assessed next+Option dispatch into a pure state guard and two
/// edge-local transitions. Both taken and final false calls still execute
/// `next` exactly once. This exposes the natural loop to the shared CFG pass.
pub(super) fn split_next_branches(blocks: &mut Vec<out::MirBlock>) -> Result<(), String> {
    let original_len = blocks.len();
    let mut predecessors = vec![Vec::new(); original_len];
    for (index, block) in blocks.iter().enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        let targets = match &block.terminator {
            T::Goto { target }
            | T::Call { target, .. }
            | T::Drop { target, .. }
            | T::BoxFree { target, .. } => vec![*target],
            T::If {
                then_target,
                else_target,
                ..
            } => vec![*then_target, *else_target],
            T::Switch {
                cases, otherwise, ..
            } => cases
                .iter()
                .map(|case| case.target)
                .chain(*otherwise)
                .collect(),
            T::Return | T::ReturnValue { .. } | T::Unreachable | T::Panic { .. } => Vec::new(),
        };
        for target in targets {
            crate::instrumentation::record_deterministic_work(1);
            predecessors
                .get_mut(target)
                .ok_or_else(|| unsupported("iterator CFG successor"))?
                .push(index);
        }
    }
    for header in 0..original_len {
        crate::instrumentation::record_deterministic_work(1);
        let Some(next) = blocks[header].statements.last().cloned() else {
            continue;
        };
        let (iterator, option, shared) = match &next {
            S::ChunkNext {
                iterator,
                option: Some(option),
                ..
            } => (iterator.clone(), option.clone(), false),
            S::SharedArrayNext {
                iterator,
                option: Some(option),
                ..
            } => (iterator.clone(), option.clone(), true),
            S::EnumerateNext {
                iterator,
                option: Some(option),
                ..
            } => (iterator.clone(), option.clone(), true),
            S::RangeNext {
                iterator,
                option: Some(option),
                ..
            } => {
                split_range_next(blocks, &predecessors, header, iterator, option, &next)?;
                continue;
            }
            _ => continue,
        };
        let T::Goto { target: dispatch } = blocks[header].terminator else {
            return Err(unsupported("iterator next continuation"));
        };
        let T::If {
            condition: tag,
            then_target,
            else_target,
        } = &blocks[dispatch].terminator
        else {
            return Err(unsupported("iterator next requires typed Option dispatch"));
        };
        let dispatched = match tag {
            E::ChunkOptionTag { option } if !shared => option,
            E::SharedArrayOptionTag { option } if shared => option,
            _ => return Err(unsupported("iterator Option kind")),
        };
        if dispatched != &option || !blocks[dispatch].statements.iter().all(|s| matches!(s, S::Site { .. }) || matches!(s, S::Assign { target: E::Local { .. }, value: E::ChunkOptionTag { option: value } | E::SharedArrayOptionTag { option: value } } if value == &option)) { return Err(unsupported("iterator next dispatch effects")) }
        // Reject external entry into the dispatch; it must denote this call.
        if predecessors[dispatch].as_slice() != [header] {
            return Err(unsupported("shared iterator next dispatch"));
        }
        let targets = [(*then_target, true), (*else_target, false)];
        let first = blocks.len();
        let site = next_site(&blocks[header]);
        for (target, yields) in targets {
            // The header's test decides whether a slice iterator yields.
            let mut next = next.clone();
            if let S::SharedArrayNext { taken, .. }
            | S::EnumerateNext { taken, .. }
            | S::ChunkNext { taken, .. } = &mut next
            {
                *taken = Some(yields);
            }
            blocks.push(sited_next_block(site, next, target));
        }
        blocks[header].statements.pop();
        blocks[header].terminator_site = site;
        blocks[header].terminator = T::If {
            condition: if shared {
                E::SharedArrayHasNext { iterator }
            } else {
                E::ChunkHasNext { iterator }
            },
            then_target: first,
            else_target: first + 1,
        };
    }
    Ok(())
}

/// [`split_next_branches`] for a range's `next`, whose `Option` is an
/// ordinary enum value its `match` reads: the dispatch is that `match` of
/// `Some` and `None`, and the guard is the range's `start < end`.
fn split_range_next(
    blocks: &mut Vec<out::MirBlock>,
    predecessors: &[Vec<usize>],
    header: usize,
    iterator: &MirLocalId,
    option: &MirLocalId,
    next: &S,
) -> Result<(), String> {
    let T::Goto { target: dispatch } = blocks[header].terminator else {
        return Err(unsupported("range next continuation"));
    };
    let T::Switch {
        scrutinee: E::Local { name },
        cases,
        otherwise: None,
    } = &blocks[dispatch].terminator
    else {
        return Err(unsupported("range next requires an Option match"));
    };
    let target = |variant: &str| {
        cases.iter().find_map(|case| match &case.label {
            out::SwitchLabel::Variant { name } if name == variant => Some(case.target),
            _ => None,
        })
    };
    let (Some(then_target), Some(else_target)) = (target("Some"), target("None")) else {
        return Err(unsupported("range next Option match"));
    };
    if name != option
        || cases.len() != 2
        || !blocks[dispatch]
            .statements
            .iter()
            .all(|s| matches!(s, S::Site { .. }))
    {
        return Err(unsupported("range next dispatch effects"));
    }
    // Reject external entry into the dispatch; it must denote this call.
    if predecessors[dispatch].as_slice() != [header] {
        return Err(unsupported("range next dispatch"));
    }
    let first = blocks.len();
    let site = next_site(&blocks[header]);
    for (target, taken) in [(then_target, true), (else_target, false)] {
        let mut next = next.clone();
        if let S::RangeNext { taken: decided, .. } = &mut next {
            *decided = Some(taken);
        }
        blocks.push(sited_next_block(site, next, target));
    }
    blocks[header].statements.pop();
    blocks[header].terminator_site = site;
    blocks[header].terminator = T::If {
        condition: E::RangeHasNext {
            iterator: iterator.clone(),
        },
        then_target: first,
        else_target: first + 1,
    };
    Ok(())
}

/// The source statement `header`'s `next` call comes from, its `for` loop:
/// the last source site before it.
fn next_site(header: &out::MirBlock) -> Option<u32> {
    header
        .statements
        .iter()
        .rev()
        .find_map(|statement| match statement {
            S::Site { site } => Some(*site),
            _ => None,
        })
}

/// A block that runs one outcome of a `next` call and goes on to `target`,
/// in the source statement the call comes from.
fn sited_next_block(site: Option<u32>, next: S, target: usize) -> out::MirBlock {
    let mut statements = Vec::with_capacity(2);
    if let Some(site) = site {
        statements.push(S::Site { site });
    }
    statements.push(next);
    out::MirBlock {
        terminator_site: site,
        statements,
        terminator: T::Goto { target },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn protocol() -> Vec<out::MirBlock> {
        vec![
            out::MirBlock {
                terminator_site: None,
                statements: vec![S::ChunkNext {
                    iterator: "iter".into(),
                    option: Some("option".into()),
                    payload: None,
                    taken: None,
                }],
                terminator: T::Goto { target: 1 },
            },
            out::MirBlock {
                terminator_site: None,
                statements: vec![],
                terminator: T::If {
                    condition: E::ChunkOptionTag {
                        option: "option".into(),
                    },
                    then_target: 2,
                    else_target: 3,
                },
            },
            out::MirBlock {
                terminator_site: None,
                statements: vec![],
                terminator: T::Goto { target: 0 },
            },
            out::MirBlock {
                terminator_site: None,
                statements: vec![],
                terminator: T::Return,
            },
        ]
    }
    #[test]
    fn a_next_call_s_outcomes_come_from_its_for_loop() {
        // The header's `next` comes from source statement 4; both outcome
        // blocks and the header's test do too.
        let mut blocks = protocol();
        blocks[0].statements.insert(0, S::Site { site: 4 });
        split_next_branches(&mut blocks).unwrap();
        assert_eq!(blocks[0].terminator_site, Some(4));
        for index in [4, 5] {
            assert_eq!(blocks[index].terminator_site, Some(4));
            assert!(matches!(
                blocks[index].statements.as_slice(),
                [S::Site { site: 4 }, S::ChunkNext { .. }]
            ));
        }
    }

    #[test]
    fn next_dispatch_retains_both_transitions_and_rejects_extra_effects_or_entries() {
        let mut blocks = protocol();
        split_next_branches(&mut blocks).unwrap();
        assert_eq!(blocks.len(), 6);
        assert!(blocks[0].statements.is_empty());
        for index in [4, 5] {
            assert!(matches!(
                blocks[index].statements.as_slice(),
                [S::ChunkNext { .. }]
            ));
        }
        for shared in [false, true] {
            let mut blocks = protocol();
            if shared {
                blocks[2].terminator = T::Goto { target: 1 };
            } else {
                blocks[1].statements.push(S::ChunkMove {
                    source: "iter".into(),
                    target: "other".into(),
                });
            }
            assert!(split_next_branches(&mut blocks).is_err());
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../../scaling_tests/languages/rust/charon/protocol/tests.rs");
    }
}
