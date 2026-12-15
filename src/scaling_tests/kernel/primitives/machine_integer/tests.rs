// Scaling tests of `src/kernel/primitives/machine_integer.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms as roots;
use crate::kernel::{IntegerTerm, MachineBinaryOp, MachineIntegerType};

#[test]
fn wide_cast_construction_and_validation_do_constant_work_on_large_operands() {
    use crate::kernel::Variable;
    for size in [16, 64, 256, 1024] {
        let mut operand = roots::int64_var(Variable(149_002));
        for _ in 0..size {
            operand = roots::binary(
                MachineIntegerType::Int64,
                MachineBinaryOp::Add,
                operand,
                roots::int64_literal(1),
            );
        }
        // Admit the written expression once, before performing a cast on the
        // held operand. The admission checks each distinct written node.
        let (value, admission_work) =
            crate::instrumentation::measure_deterministic_work(|| roots::int64_value(operand));
        assert!(
            admission_work <= size + 4,
            "size {size}, admission work {admission_work}"
        );
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let (converted, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::machine_integer::conversion::convert_value(
                value,
                MachineIntegerType::Int128,
            )
        });
        let ProgramValue::Int128(term) = converted.unwrap() else {
            unreachable!()
        };
        // The checked cast reuses the admitted operand.
        assert_eq!(work, 2, "size {size}");
        assert_eq!(
            exports,
            crate::kernel::KernelTermExport::machine_export_count()
        );
        let (accepted, validation_work) =
            crate::instrumentation::measure_deterministic_work(|| {
                MachineIntegerType::Int128.accepts_wide_operand(
                    crate::kernel::MachineOperandView::Shared(term.operand_root()),
                )
            });
        assert!(accepted);
        // The cast already owns a checked typed operand. Reading its format
        // and shape does not visit the operand or open its native output.
        assert_eq!(validation_work, 0, "size {size}");
    }
}

#[test]
fn symbolic_modulo_conversion_work_is_independent_of_operand_depth() {
    for right_nested in [false, true] {
        for size in [16, 64, 256, 1024] {
            let mut term = roots::uint64_var(super::super::super::Variable(138_002));
            for _ in 0..size {
                let one = roots::uint64_literal(1);
                term = if right_nested {
                    roots::binary(MachineIntegerType::UInt64, MachineBinaryOp::Add, one, term)
                } else {
                    roots::binary(MachineIntegerType::UInt64, MachineBinaryOp::Add, term, one)
                };
            }
            let value = roots::uint64_value(term);
            let (converted, work) = crate::instrumentation::measure_deterministic_work(|| {
                crate::kernel::machine_integer::conversion::convert_value(
                    value,
                    MachineIntegerType::Int16,
                )
            });
            assert!(matches!(converted, Some(ProgramValue::Int16(_))));
            // Conversion observes the held word and stores the checked cast.
            // The retained destination avoids writing the intermediate word.
            assert_eq!(work, 3, "size {size}, right nested {right_nested}");
        }
    }
}

#[test]
fn truncating_machine_division_work_scales_with_explicit_operations() {
    for format in formats() {
        let left = MachineIntegerConstant::from_bits(format, format.mask()).unwrap();
        let right = MachineIntegerConstant::from_unsigned(format, 3).unwrap();
        for size in [2usize, 8, 32, 128] {
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..size {
                    left.truncating_div_rem(right).unwrap();
                }
            });
            assert!(work <= 4 * size, "{format:?}, {size}: {work}");
        }
    }
}

#[test]
fn machine_integer_constant_work_is_linear_and_oversized_integer_rejection_is_constant() {
    let format = MachineIntegerFormat::new(MachineIntegerWidth::Bits128, true);
    let source =
        MachineIntegerConstant::from_signed(MachineIntegerType::Int64.format(), -1).unwrap();
    let mut previous = None;
    for size in [4, 16, 64, 256, 1024] {
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                let widened = source.checked_convert(format).unwrap();
                assert_eq!(widened.checked_convert(source.format()), Some(source));
                assert_eq!(widened.convert_modulo(source.format()), source);
            }
        });
        if let Some(previous) = previous {
            assert_eq!(work, previous * 4);
        }
        assert!(work > 0);
        previous = Some(work);
    }
    let mut previous = None;
    for bits in [256usize, 1024, 4096, 16384, 65536] {
        let value = BigInt::from(1) << bits;
        let (rejected, work) = crate::instrumentation::measure_deterministic_work(|| {
            MachineIntegerConstant::from_integer(format, &value).is_none()
        });
        assert!(rejected);
        assert!(work > 0);
        if let Some(previous) = previous {
            assert_eq!(work, previous);
        }
        previous = Some(work);
    }
    let mut previous = None;
    for size in [16, 64, 256, 1024] {
        let spelling = format!("{}1", "0".repeat(size));
        let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
            MachineIntegerConstant::parse_decimal(format, &spelling)
        });
        assert_eq!(value.unwrap().to_i128(), Some(1));
        assert_eq!(work, size + 3);
        if let Some(previous) = previous {
            assert!(work <= previous * 4);
        }
        previous = Some(work);
    }
}

/// Building σ, the 32-bit sign cast, building σ of it back, and reading an
/// index's word through it (`offset_index_word`, decision G1) inspect only
/// the operand's root: the work is the same for operands of 16 to 1,024
/// nodes. σ is a node of its own: σ of σ(x) is kept as written (R0 relates
/// it to `x` in the e-graph), its observation reads as `x`'s through both σ
/// (rule W) in the same work at every size, and a 32-bit operator over σ(x)
/// keeps σ(x) as its operand ("Every format its own nodes", step 4b).
#[test]
fn sign_cast_construction_and_word_reads_do_constant_work_on_deep_operands() {
    use crate::kernel::{
        KernelTerm, KernelTermExport, MachineBinaryOp as Op, MachineCastSpelling as Spelling,
        MachineIntegerType as Ty, MachineOperandView as V,
        test_terms::{int32_binary, int32_variable, uint32_literal},
    };
    let mut observe_works = Vec::new();
    for size in [16, 64, 256, 1024] {
        let mut operand = int32_variable(149_003);
        let other = int32_variable(149_004);
        for _ in 0..size {
            operand = int32_binary(Op::Add, operand, other.clone());
        }
        let exports = KernelTermExport::machine_export_count();
        let cast_to = |from, to, root: &KernelTerm| {
            KernelTerm::machine_cast_folded(Spelling::Generic, from, to, V::Shared(root))
        };
        let (cast, work) = crate::instrumentation::measure_deterministic_work(|| {
            cast_to(Ty::Int32, Ty::UInt32, &operand)
        });
        assert_eq!(work, 1, "size {size}");
        let ((), read_work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(matches!(
                V::Shared(&cast).cast(),
                Some((Spelling::Generic, Ty::Int32, Ty::UInt32, V::Shared(child)))
                    if child == &operand
            ));
        });
        assert_eq!(read_work, 0, "size {size}");
        let (index, index_work) =
            crate::instrumentation::measure_deterministic_work(|| cast.offset_index_word());
        assert_eq!(index, operand, "size {size}");
        assert_eq!(index_work, 0, "size {size}");
        let (back, work) = crate::instrumentation::measure_deterministic_work(|| {
            cast_to(Ty::UInt32, Ty::Int32, &cast)
        });
        assert_eq!(work, 1, "size {size}");
        let ((), back_read_work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                matches!(
                    V::Shared(&back).cast(),
                    Some((Spelling::Generic, Ty::UInt32, Ty::Int32, V::Shared(child)))
                        if child == &cast
                ),
                "σ(σ(x)) is kept as written, size {size}"
            );
            assert_eq!(back.offset_index_word(), cast, "size {size}");
        });
        assert_eq!(back_read_work, 0, "size {size}");
        let read = IntegerTerm::from_machine(Ty::Int32, V::Shared(&operand))
            .unwrap()
            .value_read()
            .clone();
        let observed =
            IntegerTerm::from_machine(Ty::Int32, V::Shared(&back)).expect("σ(σ(x)) is observable");
        let (reading, observe_work) =
            crate::instrumentation::measure_deterministic_work(|| observed.value_read().clone());
        assert_eq!(reading, read, "σ(σ(x)) reads as x, size {size}");
        observe_works.push(observe_work);
        let sum = KernelTerm::machine_binary_folded(
            Ty::UInt32,
            Op::Add,
            [V::Shared(&cast), V::Shared(&uint32_literal(1))],
        );
        assert_eq!(sum.children()[0], cast, "size {size}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
    assert!(
        observe_works.windows(2).all(|pair| pair[0] == pair[1]),
        "{observe_works:?}"
    );
}

/// The widening of a narrow value into 32 bits (rule K8, a relation) is a
/// node of its own: building it, and reading its operand through
/// `narrow_widening32_operand`, inspect only the operand's root, so the work
/// is the same for operands of 16 to 1,024 nodes. Its word is not peeled to
/// the operand, so a 32-bit operator over the widening keeps the widening.
#[test]
fn narrow_widening_construction_and_word_reads_do_constant_work_on_deep_operands() {
    use crate::kernel::{
        KernelTerm, KernelTermExport, MachineCastSpelling, MachineIntegerType as Ty,
        MachineOperandView as View,
    };
    for size in [16, 64, 256, 1024] {
        let mut sum = roots::int32_variable(149_005);
        let other = roots::int32_variable(149_006);
        for _ in 0..size {
            sum = roots::int32_binary(MachineBinaryOp::Add, sum, other.clone());
        }
        let exports = KernelTermExport::machine_export_count();
        let operand = roots::machine_cast(Ty::Int32, Ty::UInt8, sum);
        for destination in [Ty::Int32, Ty::UInt32] {
            let (cast, work) = crate::instrumentation::measure_deterministic_work(|| {
                KernelTerm::machine_cast_folded(
                    MachineCastSpelling::Generic,
                    Ty::UInt8,
                    destination,
                    View::Shared(&operand),
                )
            });
            assert_eq!(work, 1, "size {size}");
            let ((), read_work) = crate::instrumentation::measure_deterministic_work(|| {
                let view = View::Shared(&cast);
                assert!(matches!(view.narrow_widening32_operand(),
                    Some((Ty::UInt8, View::Shared(child))) if child == &operand));
                assert!(matches!(view.cast(), Some((MachineCastSpelling::Generic,
                    Ty::UInt8, to, _)) if to == destination));
            });
            assert_eq!(read_work, 0, "size {size}");
            let one = roots::machine_literal(destination, 1);
            let add_one = |root: &KernelTerm| {
                KernelTerm::machine_binary_folded(
                    destination,
                    MachineBinaryOp::Add,
                    [View::Shared(root), View::Shared(&one)],
                )
            };
            let promoted = add_one(&cast);
            assert_ne!(promoted, add_one(&operand), "size {size}");
            assert_eq!(promoted.children()[0], cast, "size {size}");
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

/// A cell `index` words into one local block.
fn read_cell(index: u64) -> crate::kernel::Address {
    crate::kernel::Address::new(
        crate::kernel::AddressBase::Concrete("local:integer-read-cells".into()),
        crate::kernel::AddressOffset::constant(8 * index as i64),
    )
}

/// Building an integer read interns its load by one hash probe
/// (`design/loads.md`, step 3a): the work to build a read of a new cell, and
/// to build one of a cell already read, is the same however many reads of
/// other cells the session already holds.
#[test]
fn building_an_integer_read_is_flat_in_the_number_of_interned_reads() {
    use crate::kernel::{ExecutionState, LoadKind};
    let mut fresh = Vec::new();
    let mut found = Vec::new();
    for reads in [16u64, 256, 4096] {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point();
        let before = crate::kernel::interned_load_count();
        for index in 0..reads {
            WrittenMachineRead::named(point.clone(), Box::new(read_cell(index)), LoadKind::Int32);
        }
        assert_eq!(
            crate::kernel::interned_load_count() - before,
            reads as usize
        );
        let (next, work) = crate::instrumentation::measure_deterministic_work(|| {
            WrittenMachineRead::named(point.clone(), Box::new(read_cell(reads)), LoadKind::Int32)
        });
        fresh.push(work);
        let (again, work) = crate::instrumentation::measure_deterministic_work(|| {
            WrittenMachineRead::named(point.clone(), Box::new(read_cell(reads)), LoadKind::Int32)
        });
        assert_eq!(again, next);
        found.push(work);
    }
    assert!(fresh.iter().all(|&work| work == fresh[0]), "{fresh:?}");
    assert!(found.iter().all(|&work| work == found[0]), "{found:?}");
}

/// A hasher that counts the bytes it is fed: a deterministic measure of how
/// much of a term hashing reads.
#[derive(Default)]
struct CountingHasher(usize);

impl std::hash::Hasher for CountingHasher {
    fn finish(&self) -> u64 {
        self.0 as u64
    }
    fn write(&mut self, bytes: &[u8]) {
        self.0 += bytes.len();
    }
}

fn hashed_bytes(value: &impl std::hash::Hash) -> usize {
    let mut hasher = CountingHasher::default();
    value.hash(&mut hasher);
    hasher.0
}

/// An address whose offset sums `terms` scaled variables: as large as the
/// caller likes, with no read inside to shortcut its comparison.
fn wide_address(terms: u64) -> crate::kernel::Address {
    use crate::kernel::{AddressOffset, Variable};
    let mut offset = AddressOffset::constant(0);
    for term in 0..terms {
        offset = AddressOffset::add(
            offset,
            crate::kernel::test_terms::int32_var_offset(Variable(149_100 + term), 4),
        );
    }
    crate::kernel::Address::new(
        crate::kernel::AddressBase::Concrete("local:integer-read-wide".into()),
        offset,
    )
}

/// Equality, hashing and ordering of an integer read compare its load's id
/// and its kind, never its address: two reads of one cell built from
/// separately built addresses hash the same number of bytes whatever the
/// address's size, while hashing the address itself grows with it.
#[test]
fn comparing_integer_reads_is_flat_in_address_size() {
    use crate::kernel::{ExecutionState, LoadKind};
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new().begin_function_entry_memory();
    let point = state.program_point();
    let mut term_bytes = Vec::new();
    let mut address_bytes = Vec::new();
    for terms in [4, 64, 512] {
        let left = WrittenMachineRead::named(
            point.clone(),
            Box::new(wide_address(terms)),
            LoadKind::Int32,
        );
        let right = WrittenMachineRead::named(
            point.clone(),
            Box::new(wide_address(terms)),
            LoadKind::Int32,
        );
        assert_eq!(left, right);
        assert_eq!(left.cmp(&right), std::cmp::Ordering::Equal);
        assert_eq!(hashed_bytes(&left), hashed_bytes(&right));
        term_bytes.push(hashed_bytes(&left));
        address_bytes.push(hashed_bytes(&wide_address(terms)));
    }
    assert!(
        term_bytes.iter().all(|&bytes| bytes == term_bytes[0]),
        "{term_bytes:?}"
    );
    assert!(
        address_bytes.windows(2).all(|pair| pair[0] < pair[1]),
        "the address itself grows: {address_bytes:?}"
    );
}

/// One cell at one read key is one load, however many reads of it are built
/// from alternating exact and indexed selections and at several widths, and
/// the next read's work is flat in how many came before.
#[test]
fn one_load_per_integer_cell_across_selections_and_widths() {
    use crate::kernel::{ExecutionState, LoadKind, ProgramType, SymbolicMemory};
    const KINDS: [LoadKind; 4] = [
        LoadKind::Int32,
        LoadKind::UInt32,
        LoadKind::UInt8,
        LoadKind::Bits64,
    ];
    let slot = read_cell(0);
    let mut samples = Vec::new();
    for reads in [4usize, 64, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let start = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(slot.base.clone(), 8));
        let written = start.clone().with_memory(start.memory().clone().store(
            slot.clone(),
            crate::kernel::test_terms::int32_literal_value(3),
        ));
        let point = written.program_point();
        let indexed = point
            .indexed_typed_version(&slot, ProgramType::Int32)
            .expect("the store's version");
        let before = crate::kernel::interned_load_count();
        let first =
            WrittenMachineRead::named(indexed.clone(), Box::new(slot.clone()), LoadKind::Int32);
        for read in 0..reads {
            let selection = if read % 2 == 0 {
                point.clone().for_exact_read()
            } else {
                indexed.clone()
            };
            let kind = KINDS[read % KINDS.len()];
            let term = WrittenMachineRead::named(selection, Box::new(slot.clone()), kind);
            assert_eq!(
                term == first,
                kind == LoadKind::Int32,
                "read {read} at {kind:?}"
            );
        }
        assert_eq!(
            crate::kernel::interned_load_count() - before,
            1,
            "one cell is one load"
        );
        let (next, work) = crate::instrumentation::measure_deterministic_work(|| {
            WrittenMachineRead::named(
                point.clone().for_exact_read(),
                Box::new(slot.clone()),
                LoadKind::Int32,
            )
        });
        assert_eq!(next, first);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );
}
