//! Search exposes historical endpoint equalities as ordinary, explicit facts.
use super::*;
use crate::kernel::proof::preservation::CellObservation;
use crate::surface::proof::smart_closures::{CitedPremise, CitedResource, denied_equality};
use crate::surface::proof::surface_lowering::lowered_negation;

/// Alternatives for proving a single separation goal. Some callers have
/// already identified the store index at the region's entry.
pub(in crate::surface::proof) enum FootprintProof<'p> {
    Known,
    IndexedStore,
    SavedIndex {
        index: &'p SyntaxTerm,
        distinct: &'p Proposition,
    },
    CoveringRange,
    Members,
}

/// Name an observation at the two selected points. This is the same cell
/// even when one endpoint would spell its address using different locals.
fn endpoint_equality(
    proof: &Proof<'_>,
    observation: &CellObservation,
    records: &RecordedStates,
    region: &CodeRegionRef,
) -> Option<CitedPremise> {
    let kernel = endpoint_proposition(observation, records, region)?;
    Some(CitedPremise {
        spelling: proof.structural_proposition_candidate(&kernel)?,
        kernel,
    })
}

fn endpoint_proposition(
    observation: &CellObservation,
    records: &RecordedStates,
    region: &CodeRegionRef,
) -> Option<Proposition> {
    let point = |kind| {
        Some(
            records
                .get(&ProgramPointRef {
                    region: region.clone(),
                    kind,
                })?
                .program_point(),
        )
    };
    observation.equality_at(
        &point(ProgramPointKind::Exit)?,
        &point(ProgramPointKind::Entry)?,
    )
}

impl<'a> crate::surface::proof::ProofSearch<'a> {
    /// Name the individual effects that a selected indexed read survived.
    /// Every proposed footprint separation and preservation is checked in
    /// an ordinary have. The final equality checks the goal's actual points.
    pub(in crate::surface::proof) fn try_indexed_read_preservation(
        search_input: &Proof<'a>,
        target: &SyntaxProposition,
        point_limit: usize,
        derive_separation: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_indexed_read_preservation");
        let SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        } = target
        else {
            return Ok(None);
        };
        let outcome = search_input.focused_outcome_data().is_some();
        // A local that read the cell earlier names its entry value too.
        let by_cell;
        let (target, right) = match right {
            SyntaxTerm::At { expression, .. }
                if outcome
                    && matches!(
                        expression.as_ref(),
                        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(_))
                    )
                    && crate::surface::proposition_names_result(target)
                    && let Some(goal) = search_input.returned_entry_read_goal(left) =>
            {
                by_cell = goal;
                let SyntaxProposition::Comparison { right, .. } = &by_cell else {
                    unreachable!("the goal by its cell is an equality");
                };
                (&by_cell, right)
            }
            _ => (target, right),
        };
        let (current, returned) = match (left, right) {
            (
                current,
                SyntaxTerm::Old(saved)
                | SyntaxTerm::At {
                    expression: saved, ..
                },
            )
            | (
                SyntaxTerm::Old(saved)
                | SyntaxTerm::At {
                    expression: saved, ..
                },
                current,
            ) if current == saved.as_ref() => (current, false),
            (_, SyntaxTerm::Old(read))
                if outcome && crate::surface::proposition_names_result(target) =>
            {
                (read.as_ref(), true)
            }
            // A returned value can raise as the read at the point it was made.
            (
                SyntaxTerm::At {
                    selector: ProgramPointSelector::ProgramPoint(_),
                    expression: read,
                },
                SyntaxTerm::Old(saved),
            ) if outcome && read == saved => (saved.as_ref(), true),
            _ => return Ok(None),
        };
        // The read is `p[i]`, or a typed load `load<T>(p)`, the cell `p[0]`.
        let (base, start) = match contract_expression_as_program_expression(current) {
            Some(ProgramExpression::Index(base, index)) => (
                SyntaxTerm::ProgramExpression(*base),
                SyntaxTerm::ProgramExpression(*index),
            ),
            // A field's byte offset still has the enclosing record's pointer
            // type. Take the field's address to retain its own cell width,
            // keeping the written field: a generic object's has no offset a
            // name could be found from.
            Some(load @ ProgramExpression::TypedLoad { .. })
                if matches!(current, SyntaxTerm::Field { .. }) =>
            {
                (
                    crate::surface::lowering::contract_c_unary(
                        current.clone(),
                        ProgramExpression::AddressOf(Box::new(load)),
                    ),
                    SyntaxTerm::IntegerLiteral("0".into()),
                )
            }
            Some(ProgramExpression::TypedLoad { pointer, .. }) => (
                SyntaxTerm::ProgramExpression(*pointer),
                SyntaxTerm::IntegerLiteral("0".into()),
            ),
            None if let SyntaxTerm::MemoryLoad { pointer, .. } = current => {
                ((**pointer).clone(), SyntaxTerm::IntegerLiteral("0".into()))
            }
            _ => return Ok(None),
        };
        let Some(view) = search_input.premise_fixed_state_view() else {
            return Ok(None);
        };
        let records = view.fixed_state.recorded_states;
        // A slice data pointer can outlive the argument markers of a
        // call. A retained result can name its storage only as a Surface
        // term. Both need the writing region instead of the last marker.
        let (retained_base, slice_base) = match &base {
            SyntaxTerm::ProgramExpression(pointer) => {
                let mut pointer = pointer;
                while let ProgramExpression::Cast {
                    expression: inner, ..
                }
                | ProgramExpression::Add(inner, _) = pointer
                {
                    pointer = inner;
                }
                let slice = matches!(pointer, ProgramExpression::SliceData(_));
                (slice, slice)
            }
            // The address of a written field.
            SyntaxTerm::CUnary { .. } if matches!(current, SyntaxTerm::Field { .. }) => {
                (false, false)
            }
            _ => (true, false),
        };
        let kept = ResourceSubject::SavedMemory {
            base,
            start,
            end: None,
        };
        let Some(kept) =
            attempt::candidate_outcome(CitedResource::capture(search_input, view, kept))?
        else {
            return Ok(None);
        };
        let Some(observation) = search_input
            .goal()
            .and_then(|goal| CellObservation::from_equality(goal, Some(&kept.kernel)))
        else {
            return Ok(None);
        };
        let mut proof = search_input.clone();
        // A returned read starts at the region whose recorded point the
        // kernel names it at, as `try_store_read_rewrite` does: regions
        // after it, such as a Rust call's operand storage markers, left its
        // memory unchanged, and the region may be older than the recent
        // points below.
        let mut named = if returned {
            crate::surface::proof::smart_closures::region_naming_returned_read(
                search_input,
                records,
            )
        } else if retained_base {
            // A call can be followed by several write-free operand
            // markers. Use the index of the write that produced this
            // memory version even when it is outside the recent points. A
            // slice read may follow a match, whose other arms ran nothing.
            crate::surface::proof::smart_closures::region_writing_memory_or_latest(
                records,
                &crate::kernel::intern_memory_ref(view.fixed_state.state.memory()),
                slice_base,
            )
        } else {
            None
        }
        .map(|region| {
            ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region,
                kind: ProgramPointKind::Exit,
            })
        });
        let mut selectors: std::collections::VecDeque<ProgramPointSelector> =
            named.iter().cloned().collect();
        selectors.extend(
            records
                .recent(point_limit)
                .into_iter()
                .map(|(selector, _)| selector)
                .filter(|selector| Some(*selector) != named.as_ref())
                .cloned(),
        );
        let close = |proof: &Proof<'a>| {
            attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
        };
        let mut chained = false;
        while let Some(selector) = &selectors.pop_front() {
            check_verification_deadline()?;
            let ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region,
                kind: ProgramPointKind::Exit,
            }) = selector
            else {
                continue;
            };
            let loop_exit = match region {
                CodeRegionRef::Loop(_) => true,
                CodeRegionRef::Region(index) if returned => {
                    search_input.execution_context().is_some_and(|context| {
                        context
                            .constants
                            .source_layout
                            .loop_index_at_header(*index)
                            .is_some()
                    })
                }
                _ => false,
            };
            if !matches!(region, CodeRegionRef::Region(_) | CodeRegionRef::Path(_))
                && !(returned && loop_exit)
            {
                continue;
            }
            let Ok(Resource::Footprint(footprint)) = records.footprint(region) else {
                continue;
            };
            if !footprint.complete || footprint.members.is_empty() {
                continue;
            }
            let separation = kept.separate_from(region, &footprint);
            let mut methods = vec![FootprintProof::Known];
            // A struct copy stores several members itself. A call's several
            // members are its whole write range, and proving each separate
            // would cost a search per member at every recent call.
            if (outcome || derive_separation || Some(selector) == named.as_ref())
                && (footprint.members.len() == 1
                    || footprint.writes_only_own_stores
                    || footprint.writes_unnamed_across_one_call())
            {
                if !loop_exit && footprint.members.len() == 1 {
                    methods.push(FootprintProof::IndexedStore);
                }
                if returned
                    || derive_separation
                    || Some(selector) == named.as_ref()
                    || footprint.writes_unnamed_across_one_call()
                {
                    methods.push(FootprintProof::Members);
                }
            }
            let separated = attempt::candidate_outcome(Self::try_memory_footprint_separation(
                &proof,
                &separation,
                &methods,
            ))?
            .flatten();
            let Some(separated) = separated else {
                continue;
            };
            let Some(equality) = endpoint_equality(&separated, &observation, records, region)
            else {
                continue;
            };
            let candidate = separated.driver().have_by_fact(equality);
            if let Some((preserved, _)) = attempt::candidate_outcome(candidate)? {
                if preserved.focused_discharged() {
                    return Ok(Some(preserved));
                }
                // The read then goes back to the write that produced the
                // memory this call started from, however many recent points
                // the calls between record.
                let writer = if footprint.writes_unnamed_across_one_call() {
                    crate::surface::proof::smart_closures::region_writing_before(
                        records, &footprint,
                    )
                } else {
                    None
                };
                // Inside a run of such calls, ask only the equality closure.
                // A full check compares the goal with every earlier link.
                chained = writer.is_some()
                    && !preserved
                        .goal()
                        .is_some_and(|goal| preserved.facts().available(goal));
                if !chained && let Some(closed) = close(&preserved)? {
                    return Ok(Some(closed));
                }
                proof = preserved;
                if let Some(writer) = writer {
                    let writer = ProgramPointSelector::ProgramPoint(ProgramPointRef {
                        region: writer,
                        kind: ProgramPointKind::Exit,
                    });
                    selectors.retain(|selector| *selector != writer);
                    selectors.push_front(writer.clone());
                    named = Some(writer);
                }
            }
        }
        // The run ended at a write this search could not step over.
        if chained {
            return close(&proof);
        }
        Ok(None)
    }

    /// Preserve an indexed read whose array base is itself a load. The store
    /// must miss both the pointer slot and the selected element.
    pub(in crate::surface::proof) fn try_loaded_array_frame(
        search_input: &Proof<'a>,
        point_limit: usize,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_loaded_array_frame");
        use super::super::surface_synthesis::{
            SynthesisRecordedPointsScope, synthesize_surface_machine_operand_expression,
            synthesize_surface_resource_subject,
        };
        use crate::kernel::{AddressOffset, CompareRelation};

        let Some(Proposition::ConditionIs(condition, true)) = search_input.goal() else {
            return Ok(None);
        };
        let Some((
            format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32),
            CompareRelation::Equal,
            [left_operand, right_operand],
        )) = condition.producer_view().comparison()
        else {
            return Ok(None);
        };
        // The current read, raised on demand, names the pointer field its
        // array base is read from; the kernel read gives the element index.
        let Some(SyntaxTerm::Index(field, _)) = search_input.machine_operand_spelling(left_operand)
        else {
            return Ok(None);
        };
        let field = *field;
        if !matches!(
            search_input.machine_operand_spelling(right_operand),
            Some(SyntaxTerm::Old(_))
        ) {
            return Ok(None);
        }
        let SyntaxTerm::Field {
            lowered:
                ProgramExpression::TypedLoad {
                    value_type: field_type,
                    ..
                },
            ..
        } = &field
        else {
            return Ok(None);
        };
        let field_type = *field_type;
        let value_type = format.program_type();
        if field_type.pointee_type() != Some(value_type) {
            return Ok(None);
        }
        let Some(kind) = crate::kernel::LoadKind::of_type(value_type) else {
            return Ok(None);
        };
        let (Some(left), Some(right)) = (
            crate::kernel::written_read_operand(left_operand),
            crate::kernel::written_read_operand(right_operand),
        ) else {
            return Ok(None);
        };
        let (left_load, left_kind) = left.identity();
        let (right_load, right_kind) = right.identity();
        if left_load == right_load || left_kind != kind || right_kind != kind {
            return Ok(None);
        }
        let width = value_type.byte_width();
        let (_, current, _) = left.written_read_parts();
        let (_, saved, _) = right.written_read_parts();
        let (Some(current_read), Some(saved_read)) =
            (current.as_loaded_value(), saved.as_loaded_value())
        else {
            return Ok(None);
        };
        if current_read.defining_address != saved_read.defining_address
            || current_read.displacement != saved_read.displacement
        {
            return Ok(None);
        }
        let Some(displacement) = current_read.displacement.shared().as_const() else {
            return Ok(None);
        };
        let width_bytes = i64::from(width);
        if displacement < 0 || displacement % width_bytes != 0 {
            return Ok(None);
        }
        let index = SyntaxTerm::IntegerLiteral((displacement / width_bytes).to_string());
        let Some(view) = search_input.premise_fixed_state_view() else {
            return Ok(None);
        };
        let binding = view.parameter_binding;
        let records = view.fixed_state.recorded_states;
        let saved_base = saved.with_offset(AddressOffset::constant(0));
        let source_region = |selector: &ProgramPointSelector| match selector {
            ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region,
                kind: ProgramPointKind::Exit | ProgramPointKind::Effect,
            }) => Some(region.clone()),
            _ => None,
        };
        let named_region = records
            .point_naming_read(&current_read.point)
            .and_then(|(selector, _)| source_region(selector));
        let recent = records.recent(point_limit);
        let candidate = named_region
            .into_iter()
            .chain(
                recent
                    .iter()
                    .filter_map(|(selector, _)| source_region(selector)),
            )
            .find_map(|region| {
                let Resource::Footprint(footprint) = records.footprint(&region).ok()? else {
                    return None;
                };
                if !footprint.complete || footprint.members.len() != 1 {
                    return None;
                }
                let Resource::Memory(written) = footprint.members.front()? else {
                    return None;
                };
                if written.single_element_width() != Some(width) {
                    return None;
                }
                let index = written
                    .start_pointer()
                    .shared_element_index_from_base_with_width(&saved_base, width)?;
                Some((region, footprint, index))
            });
        let Some((region, footprint, write_index)) = candidate else {
            return Ok(None);
        };
        let region = &region;
        let point = |region: &CodeRegionRef, kind| {
            ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: region.clone(),
                kind,
            })
        };
        let entry = point(region, ProgramPointKind::Entry);
        let Some(before) = records.get(&entry) else {
            return Ok(None);
        };
        let _recorded = SynthesisRecordedPointsScope::enter(records);
        let historical = |selector, expression| SyntaxTerm::At {
            selector,
            expression: Box::new(expression),
        };
        let at = |region, kind, expression| historical(point(region, kind), expression);
        let equal = |left, right| SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        };
        // The spelling fixes the read at the store's entry. Make sure
        // that entry still names the base of the saved element.
        let slot = current_read.defining_address;
        if crate::kernel::Address::canonical_loaded_value(&before.program_point(), &slot)
            != saved_base
        {
            return Ok(None);
        }
        let cell = |address, width| {
            Resource::Memory(crate::kernel::MemoryRange::new_with_element_width(
                address,
                &crate::kernel::KernelTerm::int32_literal(0),
                &crate::kernel::KernelTerm::int32_literal(1),
                width,
            ))
        };
        let view_range = cell(slot.clone(), field_type.byte_width());
        let Some(field_cell) = synthesize_surface_resource_subject(
            &view_range,
            binding,
            before,
            &std::collections::BTreeMap::new(),
        ) else {
            return Ok(None);
        };
        let Some(read_index) = saved.shared_element_index_from_base_with_width(&saved_base, width)
        else {
            return Ok(None);
        };
        let distinct = crate::kernel::distinct_element_indices(
            MachineIntegerType::Int32,
            read_index.operand_view(),
            write_index.operand_view(),
        );
        let Some(write_index) = synthesize_surface_machine_operand_expression(
            write_index.operand_view(),
            binding,
            before,
        ) else {
            return Ok(None);
        };
        let entry_base = historical(entry.clone(), field.clone());
        let write_index = historical(entry.clone(), write_index);
        let Some(member) = footprint.members.front() else {
            return Ok(None);
        };
        let written = CitedResource {
            kernel: member.clone(),
            spelling: ResourceSubject::SavedMemory {
                base: entry_base.clone(),
                start: write_index.clone(),
                end: None,
            },
        };
        let kept = CitedResource {
            kernel: cell(saved.clone(), width),
            spelling: ResourceSubject::SavedMemory {
                base: entry_base.clone(),
                start: index.clone(),
                end: None,
            },
        };
        let field_cell = CitedResource {
            kernel: view_range,
            spelling: field_cell,
        };
        let Some(pointer) = CellObservation::pointer(slot, field_type) else {
            return Ok(None);
        };
        let Some(kernel) = endpoint_proposition(&pointer, records, region) else {
            return Ok(None);
        };
        let pointer_equality = CitedPremise {
            kernel,
            spelling: equal(
                at(region, ProgramPointKind::Exit, field.clone()),
                entry_base,
            ),
        };
        let have = |proof: &Proof<'a>, claim| {
            attempt::candidate_outcome(proof.driver().have_by_fact(claim))
        };
        // The member and its footprint must both miss the pointer slot.
        let Some((proof, _)) = have(search_input, written.separate(&field_cell))? else {
            return Ok(None);
        };
        let Some((proof, _)) = have(&proof, field_cell.separate_from(region, &footprint))? else {
            return Ok(None);
        };
        let Some((proof, pointer_equality)) = have(&proof, pointer_equality)? else {
            return Ok(None);
        };
        let cell_separation = kept.separate_from(region, &footprint);
        let Some(mut proof) = Self::try_memory_footprint_separation(
            &proof,
            &cell_separation,
            &[FootprintProof::SavedIndex {
                index: &write_index,
                distinct: &distinct,
            }],
        )?
        else {
            return Ok(None);
        };
        let read = SyntaxTerm::Index(Box::new(field), Box::new(index));
        let Some(place) = contract_expression_as_program_expression(&read) else {
            return Ok(None);
        };
        let address = crate::surface::lowering::contract_c_unary(
            read.clone(),
            ProgramExpression::AddressOf(Box::new(place)),
        );
        let fixed_read = SyntaxTerm::MemoryLoad {
            pointer: Box::new(historical(entry.clone(), address)),
            value_type,
            volatile: false,
            pointee_constant: false,
        };
        let start = historical(entry, read);
        let observation = CellObservation::integer(saved.clone(), format);
        let edge = |region, left, right| {
            Some(CitedPremise {
                kernel: endpoint_proposition(&observation, records, region)?,
                spelling: equal(left, right),
            })
        };
        let Some(first) = edge(
            region,
            at(region, ProgramPointKind::Exit, fixed_read.clone()),
            start,
        ) else {
            return Ok(None);
        };
        let Some((next, first)) = have(&proof, first)? else {
            return Ok(None);
        };
        proof = next;
        let mut endpoint = footprint.after_point.clone();
        let mut edges = vec![first];
        for (selector, _) in recent.into_iter().rev() {
            let ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: following,
                kind: ProgramPointKind::Exit,
            }) = selector
            else {
                continue;
            };
            let Ok(Resource::Footprint(effect)) = records.footprint(following) else {
                continue;
            };
            if (effect.before_point.id() != endpoint.id()
                && &effect.before != endpoint.seen_memory().memory())
                || effect.after_point.id() == endpoint.id()
            {
                continue;
            }
            let separation = kept.separate_from(following, &effect);
            let Some((separated, _)) = have(&proof, separation)? else {
                return Ok(None);
            };
            let Some(bridge) = edge(
                following,
                at(following, ProgramPointKind::Exit, fixed_read.clone()),
                at(following, ProgramPointKind::Entry, fixed_read.clone()),
            ) else {
                return Ok(None);
            };
            let Some((next, bridge)) = have(&separated, bridge)? else {
                return Ok(None);
            };
            proof = next;
            edges.push(bridge);
            endpoint = effect.after_point.clone();
        }
        let Some(rewritten) =
            attempt::candidate_outcome(proof.driver().apply_cited_rewrite(&pointer_equality))?
        else {
            return Ok(None);
        };
        proof = rewritten;
        for edge in edges.into_iter().rev() {
            if proof.focused_discharged() {
                break;
            }
            if let Some(next) =
                attempt::candidate_outcome(proof.driver().apply_cited_rewrite(&edge))?
            {
                proof = next;
            }
        }
        if proof.focused_discharged() {
            return Ok(Some(proof));
        }
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    /// For a symbolic single-element store, the index inequality can prove
    /// separation directly. The footprint check ties the written element to
    /// the recorded store before its read equality is used.
    fn try_distinct_indexed_store_separation(
        search_input: &Proof<'a>,
        written: &Resource,
        kept: &ResourceSubject,
        range: &Resource,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_distinct_indexed_store_separation");
        let Resource::Memory(written) = written else {
            return Ok(None);
        };
        let Some(width) = written.single_element_width() else {
            return Ok(None);
        };
        let ResourceSubject::SavedMemory {
            base,
            start: _,
            end: None,
        } = kept
        else {
            return Ok(None);
        };
        let Some(view) = search_input.premise_fixed_state_view() else {
            return Ok(None);
        };
        let Some(ProgramExpression::Variable(base_name)) =
            contract_expression_as_program_expression(base)
        else {
            return Ok(None);
        };
        let binding = view.parameter_binding;
        let state = view.fixed_state.state;
        let pointer = state
            .locals()
            .get(&base_name)
            .and_then(|value| value.pointer())
            .or_else(|| {
                let position = binding.index?.position(base_name.source_name())?;
                let pointer = binding.arguments.get(position)?.pointer_literal()?;
                Some(pointer)
            });
        let Some(pointer) = pointer else {
            return Ok(None);
        };
        if pointer
            .program_type()
            .pointee_type()
            .map(ProgramType::byte_width)
            != Some(width)
        {
            return Ok(None);
        }
        let Some(index) = written
            .base()
            .shared_element_index_from_base_with_width(pointer.address(), width)
        else {
            return Ok(None);
        };
        let Some(write_index) =
            super::super::surface_synthesis::synthesize_surface_machine_operand_expression(
                index.operand_view(),
                binding,
                state,
            )
        else {
            return Ok(None);
        };
        let Resource::Memory(range) = range else {
            return Ok(None);
        };
        if range.single_element_width() != Some(width) {
            return Ok(None);
        }
        // The offset extractor accepts only exact signed word indices.
        // A wide displacement without that evidence is not a narrow index.
        let Some(read_index) = range
            .base()
            .shared_element_index_from_base_with_width(pointer.address(), width)
        else {
            return Ok(None);
        };
        let distinct = crate::kernel::distinct_element_indices(
            MachineIntegerType::Int32,
            read_index.operand_view(),
            index.operand_view(),
        );
        Self::try_distinct_index_separation(search_input, kept, &write_index, &distinct)
    }

    fn try_distinct_index_separation(
        search_input: &Proof<'a>,
        kept: &ResourceSubject,
        write_index: &SyntaxTerm,
        distinct: &Proposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_distinct_index_separation");
        let ResourceSubject::SavedMemory {
            base,
            start: read_index,
            end: None,
        } = kept
        else {
            return Ok(None);
        };
        let spelling = SyntaxProposition::Comparison {
            left: read_index.clone(),
            operator: ComparisonOperator::NotEqual,
            right: write_index.clone(),
        };
        let application = TheoremApplication {
            name: "click::separation::separate_elements".into(),
            arguments: separation_index_arguments(vec![
                base.clone(),
                write_index.clone(),
                read_index.clone(),
            ])
            .into(),
        };
        // Applying the law proves its span obligations and publishes the
        // checked separation in this footprint proof. No intervening
        // have needs to restate the application or its conclusion.
        let separate = |proof: &Proof<'a>| {
            attempt::candidate_outcome(proof.driver().apply_theorem_application(&application))
        };
        // Without the recorded disequality, an order must supply it first.
        let Some(scope) = attempt::candidate_outcome(
            search_input
                .driver()
                .open_have_kernel(distinct.clone(), spelling),
        )?
        else {
            return Ok(None);
        };
        let recorded =
            attempt::candidate_outcome(scope.driver().apply_step(ProofStep::CloseByFact))?;
        let separated = match recorded {
            Some(_) => separate(search_input)?,
            None => None,
        };
        let proof = match separated {
            Some(proof) => Some(proof),
            None => {
                let Some(proof) =
                    Self::try_index_disequality_from_order(&scope, read_index, write_index)?
                else {
                    return Ok(None);
                };
                separate(&proof)?
            }
        };
        let Some(proof) = proof else {
            return Ok(None);
        };
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    /// A strict comparison refutes equality of the two selected indices.
    /// The comparison, case assumption and rewrite all use the operands
    /// of the same checked disequality, including their program points.
    fn try_index_disequality_from_order(
        scope: &ProofScope<'a>,
        read: &SyntaxTerm,
        write: &SyntaxTerm,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_index_disequality_from_order");
        let input = scope.body();
        let Some((equality, orders)) = input
            .goal()
            .and_then(|goal| index_comparisons(goal, read, write))
        else {
            return Ok(None);
        };
        for order in orders {
            let known = || {
                input
                    .driver()
                    .open_have_kernel(order.kernel.clone(), order.spelling.clone())?
                    .driver()
                    .apply_step(ProofStep::CloseByFact)?
                    .join()
            };
            let Some(proof) = attempt::candidate_outcome(known())?
                .or_else(|| Self::retain_signed_order_bounds(input, &order, 2))
            else {
                continue;
            };
            let checked = || {
                let (branches, split, ids) =
                    proof.split_focused_if_kernel(equality.kernel.clone())?;
                let marker = branches.checkpoint();
                let equal = branches.focus_branch(ids[0])?;
                let refuted = equal
                    .driver()
                    .open_have_kernel(
                        lowered_negation(order.kernel),
                        SyntaxProposition::Not(Box::new(order.spelling)),
                    )?
                    .driver()
                    .apply_cited_rewrite(&equality)?
                    .driver()
                    .apply_step(ProofStep::CloseByFact)?
                    .join()?;
                let done = refuted
                    .driver()
                    .apply_step(ProofStep::CloseByFact)?
                    .focus_branch(ids[1])?
                    .driver()
                    .apply_step(ProofStep::CloseByFact)?;
                let body = done.join_focused_if(&marker, split, ids, equality.spelling.clone())?;
                scope.driver().with_checked_body(body).join()
            };
            if let Some(proof) = attempt::candidate_outcome(checked())? {
                return Ok(Some(proof));
            }
        }
        Ok(None)
    }

    /// Interpret the proposed read once. All alternatives see the same
    /// checked region, range, program points and lowering requirements.
    pub(in crate::surface::proof) fn try_memory_footprint_separation(
        search_input: &Proof<'a>,
        separation: &CitedPremise,
        methods: &[FootprintProof<'_>],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_memory_footprint_separation");
        let SyntaxProposition::Separate { left, right: kept } = &separation.spelling else {
            return Ok(None);
        };
        let Proposition::ResourceSeparate {
            left: region,
            right: range,
        } = &separation.kernel
        else {
            return Ok(None);
        };
        let Resource::Footprint(footprint) = region.as_ref() else {
            return Ok(None);
        };
        let Some(scope) = attempt::candidate_outcome(
            search_input
                .driver()
                .open_have_kernel(separation.kernel.clone(), separation.spelling.clone()),
        )?
        else {
            return Ok(None);
        };
        let body = scope.body();
        for method in methods {
            let checked = match method {
                FootprintProof::Known => {
                    attempt::candidate_outcome(body.driver().apply_step(ProofStep::CloseByFact))?
                }
                FootprintProof::IndexedStore if footprint.members.len() == 1 => {
                    let Some(written) = footprint.members.front() else {
                        continue;
                    };
                    Self::try_distinct_indexed_store_separation(body, written, kept, range)?
                }
                FootprintProof::IndexedStore => continue,
                FootprintProof::SavedIndex { index, distinct } => {
                    Self::try_distinct_index_separation(body, kept, index, distinct)?
                }
                FootprintProof::CoveringRange => {
                    Self::try_covering_range_separation(body, footprint, kept, range)?
                }
                FootprintProof::Members if footprint.writes_unnamed_across_one_call() => {
                    // Opening the cell selects restrictions of the facts
                    // already in scope. Prove the whole range on its parent.
                    if let Some(proof) = Self::try_kept_range_separation(
                        search_input,
                        footprint,
                        left,
                        range,
                        separation,
                    )? {
                        return Ok(Some(proof));
                    }
                    continue;
                }
                FootprintProof::Members => {
                    Self::try_footprint_members(body, footprint, kept, range)?
                }
            };
            if let Some(closed) = checked {
                return attempt::candidate_outcome(scope.driver().with_checked_body(closed).join());
            }
        }
        Ok(None)
    }

    /// The recorded write and the selected read supply both sides of
    /// each member goal. The saved spelling is only for expansion.
    fn try_footprint_members(
        search_input: &Proof<'a>,
        footprint: &crate::kernel::RegionFootprint,
        kept: &ResourceSubject,
        range: &Resource,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_footprint_members");
        let Some(view) = search_input.premise_fixed_state_view() else {
            return Ok(None);
        };
        let _recorded_points = super::super::surface_synthesis::SynthesisRecordedPointsScope::enter(
            view.fixed_state.recorded_states,
        );
        let mut proof = search_input.clone();
        for member in &footprint.members {
            check_verification_deadline()?;
            crate::instrumentation::record_deterministic_work(1);
            if !matches!(member, Resource::Memory(_)) {
                return Ok(None);
            }
            let Some(written) =
                super::super::surface_synthesis::synthesize_surface_resource_subject(
                    member,
                    view.parameter_binding,
                    view.fixed_state.state,
                    &std::collections::BTreeMap::new(),
                )
            else {
                return Ok(None);
            };
            let Some(written) =
                saved_footprint_member(view.fixed_state.recorded_states, footprint, written)
            else {
                return Ok(None);
            };
            let separation = SyntaxProposition::Separate {
                left: written,
                right: kept.clone(),
            };
            let relation = Proposition::ResourceSeparate {
                left: Box::new(member.clone()),
                right: Box::new(range.clone()),
            };
            let Some(goal) = attempt::candidate_outcome(
                proof
                    .driver()
                    .open_have_kernel(relation, separation.clone()),
            )?
            else {
                return Ok(None);
            };
            if let Some(checked) =
                attempt::candidate_outcome(goal.driver().apply_step(ProofStep::CloseByFact))?
            {
                proof = checked.join()?;
                continue;
            }
            let Some(separated) = goal
                .driver()
                .try_indexed_separation_restriction(&separation)?
            else {
                return Ok(None);
            };
            if !separated.is_complete() {
                return Ok(None);
            }
            proof = separated.join()?;
        }
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    /// State that the region's one call misses the whole range the caller
    /// kept across it around the memory to separate. That memory's bounds in
    /// the range then separate it from the call too.
    fn try_kept_range_separation(
        search_input: &Proof<'a>,
        footprint: &std::sync::Arc<crate::kernel::RegionFootprint>,
        left: &ResourceSubject,
        kept: &Resource,
        claim: &CitedPremise,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_kept_range_separation");
        let (Some(view), Resource::Memory(range)) = (search_input.premise_fixed_state_view(), kept)
        else {
            return Ok(None);
        };
        let _recorded_points = super::super::surface_synthesis::SynthesisRecordedPointsScope::enter(
            view.fixed_state.recorded_states,
        );
        let Some(member) = footprint.kept_range_around(range) else {
            return Ok(None);
        };
        let mut proof = search_input.clone();
        if member != range {
            let Some(whole) = super::super::surface_synthesis::synthesize_surface_resource_subject(
                &Resource::Memory(member.clone()),
                view.parameter_binding,
                view.fixed_state.state,
                &std::collections::BTreeMap::new(),
            )
            .and_then(|whole| {
                saved_footprint_member(view.fixed_state.recorded_states, footprint, whole)
            }) else {
                return Ok(None);
            };
            let separation = SyntaxProposition::Separate {
                left: left.clone(),
                right: whole,
            };
            let relation = Proposition::ResourceSeparate {
                left: Box::new(Resource::Footprint(footprint.clone())),
                right: Box::new(Resource::Memory(member.clone())),
            };
            let Some(separated) = attempt::candidate_outcome(
                proof
                    .driver()
                    .open_have_kernel(relation, separation)
                    .and_then(|goal| goal.driver().apply_step(ProofStep::CloseByFact))
                    .and_then(|checked| checked.join()),
            )?
            else {
                return Ok(None);
            };
            proof = separated;
        }
        attempt::candidate_outcome(
            proof
                .driver()
                .open_have_kernel(claim.kernel.clone(), claim.spelling.clone())
                .and_then(|cell| cell.driver().apply_step(ProofStep::CloseByFact))
                .and_then(|checked| checked.join()),
        )
    }

    /// Use the named store to preserve the exact field observation across
    /// its two endpoints. A struct's field resource can include padding,
    /// so use the byte extent of the load selected by the checked goal.
    /// `target` spells the goal at the region's ends and selects the region;
    /// `goal` is the goal as written, which closes by the preserved equality.
    pub(in crate::surface::proof) fn try_anchored_field_preservation(
        search_input: &Proof<'a>,
        target: &SyntaxProposition,
        address: &crate::kernel::Address,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_anchored_field_preservation");
        let SyntaxProposition::Comparison {
            left:
                SyntaxTerm::At {
                    selector: ProgramPointSelector::ProgramPoint(left),
                    expression: left_read,
                },
            operator: ComparisonOperator::Equal,
            right:
                SyntaxTerm::At {
                    selector: ProgramPointSelector::ProgramPoint(right),
                    expression: right_read,
                },
        } = target
        else {
            return Ok(None);
        };
        if left.region != right.region
            || left_read != right_read
            || !matches!(left_read.as_ref(), SyntaxTerm::Field { .. })
        {
            return Ok(None);
        }
        let exit = match (left.kind, right.kind) {
            (ProgramPointKind::Exit, ProgramPointKind::Entry) => left,
            (ProgramPointKind::Entry, ProgramPointKind::Exit) => right,
            _ => return Ok(None),
        };
        let Some(view) = search_input.premise_fixed_state_view() else {
            return Ok(None);
        };
        let Ok(Resource::Footprint(footprint)) =
            view.fixed_state.recorded_states.footprint(&exit.region)
        else {
            return Ok(None);
        };
        if !footprint.complete || footprint.members.len() != 1 {
            return Ok(None);
        }
        let observation = Resource::Memory(crate::kernel::MemoryRange::new_with_element_width(
            address.clone(),
            &crate::kernel::KernelTerm::int32_literal(0),
            &crate::kernel::KernelTerm::int32_literal(1),
            4,
        ));
        let Some(kept) = super::super::surface_synthesis::synthesize_surface_resource_subject(
            &observation,
            view.parameter_binding,
            view.fixed_state.state,
            &std::collections::BTreeMap::new(),
        ) else {
            return Ok(None);
        };
        let separation = CitedResource {
            kernel: observation,
            spelling: kept,
        }
        .separate_from(&exit.region, &footprint);
        let Some(proof) = Self::try_memory_footprint_separation(
            search_input,
            &separation,
            &[FootprintProof::Members],
        )?
        else {
            return Ok(None);
        };
        let Some(kernel) = search_input.goal() else {
            return Ok(None);
        };
        let claim = CitedPremise {
            kernel: kernel.clone(),
            spelling: target.clone(),
        };
        let claim = if left == exit {
            claim
        } else {
            let Some(reverse) = claim.reversed_equality() else {
                return Ok(None);
            };
            reverse
        };
        attempt::candidate_outcome(
            proof
                .driver()
                .open_have_kernel(claim.kernel, claim.spelling)
                .and_then(|scope| scope.driver().apply_step(ProofStep::CloseByFact))
                .and_then(|closed| closed.join())
                .and_then(|proof| proof.driver().apply_step(ProofStep::CloseByFact)),
        )
    }

    /// Supply containment for separation restriction from the introduced
    /// bounds or the reflexive containment law.
    pub(in crate::surface::proof) fn indexed_containment_step(
        goal: &CitedPremise,
    ) -> Option<(TheoremApplication, Vec<CitedPremise>)> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("indexed_containment_step");
        use crate::kernel::{CompareRelation, StoredConditionTerm};
        let (
            Proposition::ResourceContains {
                parent: outer,
                child: inner,
            },
            SyntaxProposition::Contains { parent, child },
        ) = (&goal.kernel, &goal.spelling)
        else {
            return None;
        };
        if outer == inner {
            return Some((
                TheoremApplication {
                    name: "click::separation::contains_refl".into(),
                    arguments: vec![SyntaxTerm::Resource(Box::new(parent.clone()))].into(),
                },
                Vec::new(),
            ));
        }
        let (Resource::Memory(range), Resource::Memory(cell)) = (outer.as_ref(), inner.as_ref())
        else {
            return None;
        };
        let format = range.kind().machine_format();
        if cell.kind().machine_format() != format {
            return None;
        }
        let ResourceSubject::SavedMemory {
            base,
            start: index,
            end: None,
        } = child
        else {
            return None;
        };
        let (lo, hi) = match parent {
            ResourceSubject::Memory(ContractSegment {
                surface: ContractSegmentSurface::Range { start, end, .. },
                ..
            })
            | ResourceSubject::SavedMemory {
                start,
                end: Some(end),
                ..
            } => (start, end),
            _ => return None,
        };
        let [a, b] = range.stored_bounds();
        let [i, _] = cell.stored_bounds();
        let bound = |relation, operands, left: &SyntaxTerm, right: &SyntaxTerm| CitedPremise {
            kernel: Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison(format, relation, operands),
                true,
            ),
            spelling: SyntaxProposition::Comparison {
                left: left.clone(),
                operator: ComparisonOperator::from(relation),
                right: right.clone(),
            },
        };
        let premises = vec![
            bound(
                CompareRelation::LessEqual,
                [a.operand_view(), i.operand_view()],
                lo,
                index,
            ),
            bound(
                CompareRelation::LessThan,
                [i.operand_view(), b.operand_view()],
                index,
                hi,
            ),
        ];
        let application = TheoremApplication {
            name: "click::separation::contains_element".into(),
            arguments: separation_index_arguments(vec![
                base.clone(),
                lo.clone(),
                hi.clone(),
                index.clone(),
            ])
            .into(),
        };
        Some((application, premises))
    }

    /// Discover already recorded footprint separations only in smart search.
    /// The resulting proof applies explicit preservation at each endpoint;
    /// replay neither enumerates facts nor follows memory history.
    pub(in crate::surface::proof) fn try_recorded_footprint_preservation(
        search_input: &Proof<'a>,
        source: &SyntaxProposition,
        target: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_recorded_footprint_preservation");
        if preservation_read(source, target).is_none() {
            return Ok(None);
        }
        let Some(spellings) = search_input.context_surface_propositions() else {
            return Ok(None);
        };
        let mut premises = Vec::new();
        for fact in search_input.facts().propositions() {
            check_verification_deadline()?;
            crate::instrumentation::record_deterministic_work(1);
            let Proposition::ResourceSeparate { left, .. } = fact else {
                continue;
            };
            if !matches!(left.as_ref(), crate::kernel::Resource::Footprint(_)) {
                continue;
            }
            // A fact proved inside the current nested proof has its written
            // form in the proof's own map, not the context's.
            let premise = match search_input.local_surface_facts().recorded_surface(fact) {
                Some(local) => local,
                None => spellings.surface(fact)?,
            };
            if preservation_separation_matches(source, target, premise) {
                premises.push(CitedPremise {
                    kernel: fact.clone(),
                    spelling: premise.clone(),
                });
            }
        }
        Self::try_preservation_chain(search_input, source, target, &premises)
    }

    pub(in crate::surface::proof) fn try_history_indexed_equalities(
        search_input: &Proof<'a>,
        source: &SyntaxProposition,
        target: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_history_indexed_equalities");
        if old_reflexive_transport_source(target).as_ref() != Some(source) {
            return Ok(None);
        }
        let SyntaxProposition::Comparison {
            left: read,
            operator: ComparisonOperator::Equal,
            right: SyntaxTerm::Old(old),
        } = target
        else {
            return Ok(None);
        };
        let returned = read != old.as_ref();
        if returned && !crate::surface::proposition_names_result(target) {
            return Ok(None);
        }
        let Some(ProgramExpression::Index(base, index)) =
            contract_expression_as_program_expression(old)
        else {
            return Ok(None);
        };
        let kept = ResourceSubject::SavedMemory {
            base: SyntaxTerm::ProgramExpression(*base),
            start: SyntaxTerm::ProgramExpression(*index),
            end: None,
        };
        let Some(view) = search_input.premise_fixed_state_view() else {
            return Ok(None);
        };
        let kept = if returned {
            let Some(kept) =
                attempt::candidate_outcome(CitedResource::capture(search_input, view, kept))?
            else {
                return Ok(None);
            };
            Some(kept)
        } else {
            None
        };
        let Some(observation) = search_input.goal().and_then(|goal| {
            CellObservation::from_equality(goal, kept.as_ref().map(|value| &value.kernel))
        }) else {
            return Ok(None);
        };
        let records = view.fixed_state.recorded_states;
        let mut proof = search_input.clone();
        for (selector, _) in records.iter() {
            check_verification_deadline()?;
            let ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: region @ CodeRegionRef::Region(_),
                kind: ProgramPointKind::Entry,
            }) = selector
            else {
                continue;
            };
            // For a result read, first expose a stated separation covering
            // this store. A failed candidate leaves the original proof alone.
            let candidate = if let Some(kept) = &kept {
                let Ok(Resource::Footprint(recorded)) = records.footprint(region) else {
                    continue;
                };
                if !recorded.complete
                    || recorded.members.len() != 1
                    || !matches!(recorded.members.front(), Some(Resource::Memory(_)))
                {
                    continue;
                }
                let separation = kept.separate_from(region, &recorded);
                let Some(separated) =
                    attempt::candidate_outcome(Self::try_memory_footprint_separation(
                        search_input,
                        &separation,
                        &[FootprintProof::CoveringRange],
                    ))?
                    .flatten()
                else {
                    continue;
                };
                separated
            } else {
                proof.clone()
            };
            let Some(equality) = endpoint_equality(&candidate, &observation, records, region)
            else {
                continue;
            };
            let candidate = (|| {
                let (unchanged, _) = candidate.driver().have_by_fact(equality)?;
                if returned {
                    unchanged.driver().apply_step(ProofStep::CloseByFact)
                } else {
                    Ok(unchanged)
                }
            })();
            if let Some(unchanged) = attempt::candidate_outcome(candidate)? {
                if returned {
                    return Ok(Some(unchanged));
                }
                proof = unchanged;
            }
        }
        if returned {
            return Ok(None);
        }
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    /// Use the checked cell and the recorded write as the index key.
    /// State the separation for the covering side of the selected fact.
    fn try_covering_range_separation(
        search_input: &Proof<'a>,
        footprint: &crate::kernel::RegionFootprint,
        kept: &ResourceSubject,
        cell: &Resource,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_covering_range_separation");
        let (Some(spellings), Some(written @ Resource::Memory(written_range))) = (
            search_input.context_surface_propositions(),
            footprint.members.front(),
        ) else {
            return Ok(None);
        };
        let Some(candidates) = search_input
            .facts()
            .assumptions()
            .resource_separation_candidates(written, cell)
        else {
            return Ok(None);
        };
        for candidate in candidates {
            check_verification_deadline()?;
            crate::instrumentation::record_deterministic_work(1);
            let Proposition::ResourceSeparate { left, right } = candidate else {
                continue;
            };
            let Some(mut surface) = spellings.recorded_requirement_surface(candidate) else {
                continue;
            };
            while let SyntaxProposition::At { proposition, .. } = surface {
                surface = proposition;
            }
            let SyntaxProposition::Separate {
                left: lhs,
                right: rhs,
            } = surface
            else {
                continue;
            };
            let same_storage = |resource: &Resource| {
                matches!(resource, Resource::Memory(range)
                    if range.base().base == written_range.base().base)
            };
            let (covering, spelling) = if same_storage(left) {
                (left, lhs)
            } else if same_storage(right) {
                (right, rhs)
            } else {
                continue;
            };
            let relation = Proposition::ResourceSeparate {
                left: covering.clone(),
                right: Box::new(cell.clone()),
            };
            let separation = SyntaxProposition::Separate {
                left: spelling.clone(),
                right: kept.clone(),
            };
            let checked = (|| {
                let goal = search_input
                    .driver()
                    .open_have_kernel(relation, separation)?;
                let separated = goal.driver().apply_step(ProofStep::CloseByFact)?.join()?;
                separated.driver().apply_step(ProofStep::CloseByFact)
            })();
            if let Some(done) = attempt::candidate_outcome(checked)? {
                return Ok(Some(done));
            }
        }
        Ok(None)
    }
}

/// A written range whose bounds are not current C expressions, such as a
/// dead local or a call's result, is a saved descriptor: `memory(base[i..j])`
/// with a current base reads back only when the bounds are current. Its base
/// is spelled at the exit of the region whose footprint it is, the point the
/// range was written at, `memory(at(R.exit, base)[i..j])`; the bounds stay
/// evaluated in the current state, as the descriptor's syntax reads them.
/// One lookup of the footprint's region. A current descriptor, a single
/// cell, or a range whose base already reads back is returned as it is.
fn saved_footprint_member(
    records: &RecordedStates,
    footprint: &crate::kernel::RegionFootprint,
    written: ResourceSubject,
) -> Option<ResourceSubject> {
    let ResourceSubject::SavedMemory { base, start, end } = written else {
        return Some(written);
    };
    if end.is_none() || crate::surface::parser::saved_memory_base_reads_back(&base) {
        return Some(ResourceSubject::SavedMemory { base, start, end });
    }
    let selector = ProgramPointSelector::ProgramPoint(ProgramPointRef {
        region: records.footprint_region(footprint)?,
        kind: ProgramPointKind::Exit,
    });
    Some(ResourceSubject::SavedMemory {
        base: SyntaxTerm::At {
            selector,
            expression: Box::new(base),
        },
        start,
        end,
    })
}

/// Keep the format selected for the index operands. An unsigned index
/// must not acquire a signed comparison just because it fits in a word.
fn index_comparisons(
    distinct: &Proposition,
    read: &SyntaxTerm,
    write: &SyntaxTerm,
) -> Option<(CitedPremise, [CitedPremise; 2])> {
    use crate::kernel::{CompareRelation, IntegerComparisonOperator, StoredConditionTerm};
    let equality = CitedPremise {
        kernel: denied_equality(distinct)?,
        spelling: SyntaxProposition::Comparison {
            left: read.clone(),
            operator: ComparisonOperator::Equal,
            right: write.clone(),
        },
    }
    .reversed_equality()?;
    let [forward, reverse] = if let Some((format, CompareRelation::Equal, [a, b], true)) =
        equality.kernel.machine_comparison_operands()
    {
        [[a, b], [b, a]].map(|operands| {
            StoredConditionTerm::written_machine_comparison(
                format,
                CompareRelation::LessThan,
                operands,
            )
        })
    } else {
        let (IntegerComparisonOperator::Equal, [a, b], true) =
            equality.kernel.written_integer_comparison()?
        else {
            return None;
        };
        [
            IntegerComparisonOperator::LessThan.written(a.clone(), b.clone()),
            IntegerComparisonOperator::LessThan.written(b, a),
        ]
    };
    let less = |condition, left: &SyntaxTerm, right: &SyntaxTerm| CitedPremise {
        kernel: Proposition::condition_is(condition, true),
        spelling: SyntaxProposition::Comparison {
            left: left.clone(),
            operator: ComparisonOperator::LessThan,
            right: right.clone(),
        },
    };
    Some((
        equality,
        [less(forward, write, read), less(reverse, read, write)],
    ))
}
