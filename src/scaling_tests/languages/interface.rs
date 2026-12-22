// Scaling tests of src/languages/interface.rs. The importer collects
// typed declarations once per function, independent of loop annotations.
use super::*;

// Index work is one traversal, independent of how many typed locals the
// selected function declares. Distinct frontend bindings retain types.
#[test]
fn local_pointer_types_index_once_with_linear_work() {
    for count in [16, 64, 256] {
        let mut body = crate::kernel::program_skip();
        for index in 0..count {
            body = crate::kernel::program_seq(
                body,
                crate::kernel::program_declare(
                    format!("local_{index}"),
                    if index % 2 == 0 {
                        ProgramType::UInt8.ptr()
                    } else {
                        ProgramType::UInt64.ptr()
                    },
                ),
            );
        }
        let function =
            crate::kernel::program_function(ProgramType::Void, "locals", Vec::new(), body);
        let interface = ImportedFunction::external(
            InterfaceType::from(ProgramType::Void),
            "locals".into(),
            Vec::new(),
        );
        let (imported, setup) = crate::instrumentation::measure_deterministic_work(|| {
            interface.with_prelowered_kernel_function(function)
        });
        assert_eq!(setup, 0, "an unused function should not index its body");
        let copy = imported.clone();
        let (types, work) =
            crate::instrumentation::measure_deterministic_work(|| imported.local_types());
        let (shared, repeat) =
            crate::instrumentation::measure_deterministic_work(|| copy.shared_local_types());
        assert_eq!(repeat, 0, "a copy re-indexed the same body");
        assert!(std::ptr::eq(types, shared.as_ref()));
        assert!(work >= count);
        assert!(
            work <= 2 * count + 1,
            "{work} steps for {count} declarations"
        );
        assert_eq!(types.len(), count);
        for index in 0..count {
            assert_eq!(
                types[&BindingName::from(format!("local_{index}"))]
                    .to_kernel_type()
                    .pointee()
                    .unwrap(),
                if index % 2 == 0 {
                    ProgramType::UInt8
                } else {
                    ProgramType::UInt64
                }
            );
        }
    }
}

// Looking up the padding after one member or a run of adjacent links
// visits that run, regardless of the rest of the declaration.
#[test]
fn field_ranges_seek_directly_to_their_first_member() {
    for count in [16u32, 128, 1024, 8192] {
        let ty = InterfaceType::struct_type("node").ptr();
        let fields = (0..count)
            .map(|i| (format!("link_{}", count - i), ty, i * 8, 8))
            .collect();
        let layout = RecordLayout::from_explicit_fields(fields, count * 8, 8).unwrap();
        let (names, work) = crate::instrumentation::measure_deterministic_work(|| {
            layout
                .fields_from_byte_offset((count - 3) * 8)
                .take(2)
                .map(|(name, _)| name)
                .collect::<Vec<_>>()
        });
        assert_eq!(names, ["link_3", "link_2"]);
        assert_eq!(work, 2, "declaration of {count} fields");
    }
}
