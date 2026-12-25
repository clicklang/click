//! A pure read is one application of a decoding at a selected version.
//! The memory producer chooses that version. Access rights, the written
//! point and checked equations across versions remain with their owners.
use super::*;
use crate::kernel::{CarrierWidth as W, LoadKind as K};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum ReadResult {
    Scalar(K),
    Float(crate::kernel::KernelFloatType),
    Algebraic(crate::kernel::AlgebraicType),
    PointerAddress(K),
    Provenance,
    Bounds,
}

pub(super) fn word64_kind() -> K {
    K::of_type(crate::kernel::ProgramType::UInt64).expect("64-bit integer load")
}

/// A slice count observes the entire slice. A 32-bit word must be an
/// actual four-byte scalar, even though its load kind can also stand for
/// the representation of a pointer.
pub(super) fn scalar_cell_bytes(kind: K) -> u32 {
    if kind == K::SliceCount {
        crate::kernel::WIDE_POINTER_BYTE_WIDTH
    } else {
        kind.byte_width()
    }
}

impl TermClasses {
    pub(super) fn intern_uint64_read(&mut self, point: &ProgramPoint, address: &Address) -> u64 {
        let cell = self.cell_address(address);
        let kind = word64_kind();
        let id = self.intern_read(point.congruence_read_key(), ReadResult::Scalar(kind), cell);
        if !self.registered_scalar_reads.contains(&id) {
            self.registered_scalar_reads = self.registered_scalar_reads.with_value(id);
            self.pending_call_kept_reads.push((
                id,
                point.clone(),
                address.clone(),
                kind,
                kind.byte_width(),
            ));
        }
        id
    }

    /// The operand of a read: the pointer, not its integer address. A freed
    /// block's address can be a later block's, and frames keep the two
    /// blocks' cells apart, so equal integer addresses read equal bytes only
    /// when the pointers are equal.
    pub(super) fn cell_address(&mut self, cell: &Address) -> u64 {
        self.address(cell.base.clone(), cell.offset.clone()).0
    }

    pub(super) fn intern_read(
        &mut self,
        version: ReadKey,
        result: ReadResult,
        address: u64,
    ) -> u64 {
        let head = self.intern_node(Node::Read(version, result));
        self.apply(head, address)
    }

    /// Substituting a pointer witness into a quantified read leaves the
    /// read at its written point. Relate it to the ordinary read without
    /// changing either term. The point's touch index covers the entire
    /// object of an unknown-size T, including bytes past the model width.
    pub(super) fn intern_algebraic_read(
        &mut self,
        point: &ProgramPoint,
        pointer: &Address,
        ty: crate::kernel::AlgebraicType,
    ) -> u64 {
        let address = self.cell_address(pointer);
        let key = point.congruence_read_key();
        let id = self.intern_read(key, ReadResult::Algebraic(ty.clone()), address);
        if ty.is_parameter()
            && point.is_exact_read()
            && point.has_certified_read_view()
            && let Some(version) = point
                .unchanged_since_extent(pointer, crate::kernel::AccessExtent::of_algebraic(&ty))
            && version.congruence_read_key() != key
        {
            let source = self.intern_read(
                version.congruence_read_key(),
                ReadResult::Algebraic(ty.clone()),
                address,
            );
            self.pending_parameter_reads
                .push(super::PendingParameterRead::Unchanged((id, source)));
        }
        if !self.registered_scalar_reads.contains(&id) {
            self.registered_scalar_reads = self.registered_scalar_reads.with_value(id);
            self.pending_parameter_reads
                .push(super::PendingParameterRead::AcrossCall(
                    id,
                    point.clone(),
                    pointer.clone(),
                    ty,
                ));
        }
        id
    }

    /// A pointer's metadata is selected from the cell that supplied the
    /// complete pointer. Equality of the resulting numeric words says
    /// nothing about those cells or their owners.
    pub(super) fn pointer_domain_read(
        &mut self,
        read: &crate::kernel::LoadedPointerView,
        result: ReadResult,
    ) -> u64 {
        let cell = &read.defining_address;
        let address = self.address(cell.base.clone(), cell.offset.clone()).0;
        self.intern_read(read.point.congruence_read_key(), result, address)
    }

    /// Keep names for registered loads and handle a name acquiring its
    /// producer after the graph first saw it. The exact width guard prevents
    /// a wider observation from taking on a narrower read's equations.
    pub(super) fn enqueue_scalar_read(&mut self, id: u64, node: &Node) {
        let Node::Bits(width, atom) = node else {
            return;
        };
        let width = *width;
        if self.registered_scalar_reads.contains(&id) {
            return;
        }
        let Some(read) = crate::kernel::eval::scalar_read_observation(atom.operand_view()) else {
            return;
        };
        let kind = read.kind;
        if kind.written_integer_format().is_none()
            || W::of_load(kind) != width
            || read.bytes != scalar_cell_bytes(kind)
        {
            return;
        }
        self.registered_scalar_reads = self.registered_scalar_reads.with_value(id);
        match kind {
            K::UInt32 => self.pending_unsigned_word_reads.push((
                id,
                read.point.clone(),
                read.pointer.clone(),
            )),
            K::Int8 | K::Int16 | K::Int128 => {
                self.pending_signed_reads
                    .push((id, read.point.clone(), read.pointer.clone(), kind))
            }
            _ => {}
        }
        self.pending_scalar_reads
            .push((id, read.point, read.pointer, kind));
    }

    pub(super) fn register_scalar_read(
        &mut self,
        id: u64,
        point: ProgramPoint,
        pointer: Address,
        kind: K,
    ) {
        crate::instrumentation::record_deterministic_work(1);
        #[cfg(any(test, feature = "test-support"))]
        crate::kernel::mixed_read_names::observe(&point, &pointer, kind);
        let address = self.cell_address(&pointer);
        let head = self.intern_node(Node::Read(
            point.congruence_read_key(),
            ReadResult::Scalar(kind),
        ));
        // The scalar atom is already an exact spelling of this application.
        // Reuse its id to retain load witnesses and avoid a forwarding union.
        self.register_application(id, Application::Apply(head, address));
        self.pending_call_kept_reads
            .push((id, point, pointer, kind, scalar_cell_bytes(kind)));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms::{int32_var, scale_int32_root};
    use crate::kernel::{SymbolicMemory, VerificationSession};

    #[test]
    fn selected_reads_substitute_in_one_version_and_keep_the_decoding() {
        let _session = VerificationSession::enter();
        let cell = |id| {
            Address::new(
                "array".into(),
                scale_int32_root(int32_var(Variable(id)), 16),
            )
        };
        let (a, b) = (cell(3001), cell(3002));
        let memory = SymbolicMemory::new().with_block("array", 4096);
        let point = ProgramPoint::starting_at(&memory).for_exact_read();
        let other = ProgramPoint::starting_at(&memory.with_block("new", 8)).for_exact_read();
        assert_ne!(point.read_key(), other.read_key());
        let read =
            |classes: &mut TermClasses, version: &ProgramPoint, address: &Address, kind: K| {
                let cell = crate::kernel::eval::select_exact_scalar_cell(
                    version,
                    address,
                    kind,
                    scalar_cell_bytes(kind),
                );
                let id = classes.intern_selected_read(&cell.written_read(kind));
                classes.register_pending_loads();
                id
            };
        for kind in [
            K::Int8,
            K::UInt8,
            K::Int16,
            K::UInt16,
            K::Int32,
            K::UInt32,
            word64_kind(),
            K::SliceCount,
            K::Int128,
            K::UInt128,
        ] {
            for early in [true, false] {
                let mut graph = TermClasses::default();
                let left = graph.address(a.base.clone(), a.offset.clone()).0;
                let right = graph.address(b.base.clone(), b.offset.clone()).0;
                let mut sibling = graph.clone();
                if early {
                    graph.add_address_equality(left, right);
                }
                let x = read(&mut graph, &point, &a, kind);
                let y = read(&mut graph, &point, &b, kind);
                if !early {
                    assert_ne!(graph.root(x), graph.root(y), "{kind:?}");
                    graph.add_address_equality(left, right);
                }
                assert_eq!(graph.root(x), graph.root(y), "{kind:?} early={early}");
                let z = read(&mut graph, &other, &a, kind);
                assert_ne!(graph.root(x), graph.root(z), "{kind:?}");
                if kind == K::SliceCount {
                    let word = read(&mut graph, &point, &b, word64_kind());
                    assert_ne!(graph.root(x), graph.root(word));
                }
                let u = read(&mut sibling, &point, &a, kind);
                let v = read(&mut sibling, &point, &b, kind);
                sibling.join(MergeRule::MachineEquality, (u, v));
                assert_ne!(sibling.root(left), sibling.root(right), "{kind:?}");
            }
        }
    }
}
