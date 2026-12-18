//! The same checked addresses occur in reads, pointer fields and
//! predicates. Preserve the role of each occurrence under abstraction.
//! Every free component still uses its usual class in the graph.
use super::*;

/// A complete pointer contains both structured and wrapping addresses.
/// Equality of the wrapping address has no consequences for the other roles.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::kernel::equality_graph::terms) enum AddressRole {
    Numeric,
    Structured,
    Provenance,
    Owner,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::kernel::equality_graph::terms) enum Bounds {
    Root,
    Opaque,
    Subobject,
}

/// Reads and numeric address observations can have an open byte offset.
/// Use the producer's version even when the cell depends on a bound index.
pub(super) fn cell(term: &KernelTerm) -> Option<(Template, &SharedAddress)> {
    let (point, address, result) = match term.node() {
        K::IntegerAddress { address, .. } => return Some((Template::NumericAddress, address)),
        K::MemoryLoad {
            point,
            address,
            kind,
            ..
        } => {
            // A 32-bit descriptor can also name a complete pointer read.
            // Require the same typed width as ordinary read registration.
            let read = crate::kernel::eval::scalar_read_observation(
                crate::kernel::MachineOperandView::Shared(term),
            )?;
            if read.bytes != super::super::reads::scalar_cell_bytes(*kind) {
                return None;
            }
            (point, address, ReadResult::Scalar(*kind))
        }
        K::AlgebraicRead(read) => {
            let KernelType::Algebraic(ty) = term.ty() else {
                unreachable!("algebraic read")
            };
            let (point, address) = read.parts();
            (point, address, ReadResult::Algebraic(ty.clone()))
        }
        K::FloatRead(read) => {
            let (point, address) = read.parts();
            (
                point,
                address,
                ReadResult::Float(FloatOperandView::Shared(term).format()),
            )
        }
        _ => return None,
    };
    Some((Template::Read(point.congruence_read_key(), result), address))
}

impl Scope {
    pub(super) fn bound_base(&self, base: &AddressBase) -> Option<usize> {
        let (AddressBase::Symbolic(name) | AddressBase::FunctionSymbolic(name)) = base else {
            return None;
        };
        let first = self.position(*name, BindingCarrier::Program)?;
        let KernelType::Program(ty) = self.stack[first].1 else {
            return None;
        };
        let callback = matches!(ty, ProgramType::FunctionPointer(_));
        (callback == matches!(base, AddressBase::FunctionSymbolic(_))
            && (ty.is_pointer() || ty.is_slice_pointer()))
        .then_some(first)
    }

    pub(super) fn address_part<'a>(
        &mut self,
        graph: &mut TermClasses,
        term: &KernelTerm,
        role: AddressRole,
        address: &'a SharedAddress,
        local: Option<usize>,
        offset: Part<'a>,
    ) -> Part<'a> {
        let first = local.unwrap_or(usize::MAX).min(offset.first());
        if first == usize::MAX {
            return Part::FreeAddress(role, address);
        }
        if matches!(role, AddressRole::Provenance | AddressRole::Owner)
            && !matches!(address.offset().node(), Offset::Constant(0))
        {
            // A nontrivial allocation name has no decomposition into
            // a numerical base and displacement.
            return Part::Open {
                node: self.payload(graph, term),
                first: 0,
            };
        }
        let block;
        let base = if let Some(index) = local {
            self.bound(graph, &self.stack[index].1, index)
        } else {
            block = Address::new(address.atom().clone(), AddressOffset::constant(0));
            Part::FreeAddress(role, block.shared())
        };
        graph.open_application(
            &KernelType::Integer,
            Template::Address(role),
            &[base, offset],
            first,
        )
    }

    pub(super) fn visit_pointer<'a>(
        &self,
        graph: &mut TermClasses,
        term: &'a KernelTerm,
        pointer: &'a SharedPointer,
        pending: &mut Vec<Task<'a>>,
        parts: &mut Vec<Part<'a>>,
    ) {
        let p = pointer.node();
        if let Some(name) = plain_pointer_name(pointer)
            && let Some(first) = self.position(name, BindingCarrier::Program)
        {
            parts.push(self.bound(graph, &KernelType::Program(p.program_type), first));
            return;
        }
        // Mirror the complete pointer constructor. Each field
        // is evaluated in its own domain. In particular the
        // selected subobject width is a term, as is a wide count.
        let bounds = if p.array.bounds().is_some() {
            Bounds::Subobject
        } else if p.array.is_known() {
            Bounds::Root
        } else {
            Bounds::Opaque
        };
        let count = pointer.element_count_root();
        pending.push(Task::FinishPointer(pointer, bounds, parts.len()));
        if let Some(count) = count {
            pending.push(Task::Visit(count));
        }
        pending.push(Task::Address(term, AddressRole::Numeric, &p.address));
        if let Some(range) = p.array.bounds() {
            pending.push(Task::Address(term, AddressRole::Structured, &range.start));
            pending.push(Task::Visit(range.width()));
        } else if !p.array.is_known() {
            pending.push(Task::Address(
                term,
                AddressRole::Owner,
                p.array.owner().unwrap_or(&p.provenance),
            ));
        }
        pending.push(Task::Address(term, AddressRole::Provenance, &p.provenance));
    }
}

impl TermClasses {
    pub(super) fn mark_pointer_cases(
        &mut self,
        term: &KernelTerm,
        op: &Template,
        args: &mut [Part<'_>],
    ) {
        // When a branch is selected the written null case
        // determines which comparison will be performed.
        // Preserve that distinction just as condition_tree does.
        if matches!(op, Template::Predicate(ConditionKind::PointerCasesEq))
            || term.pointer_choice_type().is_some()
        {
            for (child, part) in term.children().iter().zip(args.iter_mut()) {
                if let Some(value) = child.pointer_payload() {
                    let case = Template::PointerCase(value.node().address.is_null());
                    *part = self.open_application(child.ty(), case, &[*part], part.first());
                }
            }
        }
    }
}

/// Recognize only a complete symbolic binding. A moved address, a
/// different owner or a separately supplied count is not a bare name.
pub(super) fn plain_pointer_name(value: &crate::kernel::SharedPointer) -> Option<Variable> {
    use crate::kernel::KernelArrayObject as Array;
    let p = value.node();
    if p.qualifiers.is_some() || !matches!(p.address.offset().node(), Offset::Constant(0)) {
        return None;
    }
    match p.address.atom() {
        AddressBase::Symbolic(name)
            if p.provenance == p.address
                && matches!(&p.array, Array::Opaque(Some(owner)) if owner == &p.address) =>
        {
            match value.element_count_root() {
                None if !p.program_type.is_slice_pointer() => Some(*name),
                Some(count)
                    if p.program_type.is_slice_pointer()
                        && matches!(count.node(), K::Variable(v) if v.counted_slice()==Some(*name)) =>
                {
                    Some(*name)
                }
                _ => None,
            }
        }
        AddressBase::FunctionSymbolic(name)
            if p.provenance.is_null()
                && matches!(p.array, Array::Allocation)
                && matches!(p.program_type, ProgramType::FunctionPointer(_))
                && value.element_count_root().is_none() =>
        {
            Some(*name)
        }
        _ => None,
    }
}
