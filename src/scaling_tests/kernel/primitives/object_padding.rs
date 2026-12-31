// Scaling tests of `src/kernel/primitives/object_padding.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

/// The work of opening a clause over `count` objects, a field and a gap access,
/// and a store to the gap, beside `unrelated` other parameters' clauses.
fn work(count: u32, unrelated: u64) -> [usize; 4] {
    // A session of its own, so that no case finds another's interned states.
    let _session = crate::kernel::VerificationSession::enter();
    let start = parameter(72_000);
    let mut memory = SymbolicMemory::new();
    for id in 0..unrelated {
        memory = memory.with_object_padding(&parameter(73_000 + id), Some(count), &record());
    }
    let last = start.offset_by_bytes(8 * (count - 1));
    let (_, open) = crate::instrumentation::measure_deterministic_work(|| {
        memory = memory
            .clone()
            .with_object_padding(&start, Some(count), &record());
    });
    let (met, field) = crate::instrumentation::measure_deterministic_work(|| {
        meets(&memory, &last.offset_by_bytes(4), 4)
    });
    assert!(!met);
    let (met, gap) = crate::instrumentation::measure_deterministic_work(|| {
        meets(&memory, &last.offset_by_bytes(1), 1)
    });
    assert!(met);
    let (_, store) = crate::instrumentation::measure_deterministic_work(|| {
        memory.write_padding(&last.offset_by_bytes(1), 3);
    });
    assert!(!meets(&memory, &last.offset_by_bytes(1), 3));
    [open, field, gap, store]
}

#[test]
fn padding_work_is_independent_of_array_length_and_unrelated_clauses() {
    // One entry to start with: the first state of a session costs more.
    let expected = work(1, 1);
    for count in [1, 64, 4096, 1 << 20] {
        for unrelated in [1, 16, 256] {
            assert_eq!(work(count, unrelated), expected, "{count} {unrelated}");
        }
    }
}

#[test]
fn an_indexed_local_costs_the_same_beside_any_other_storage() {
    let work = |unrelated: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let local = |name: String| SymbolicMemory::local_pointer(name.as_str());
        let start = local("a".to_owned());
        let mut memory = SymbolicMemory::new();
        let initialized = &mut Arc::make_mut(&mut memory.heap).initialized;
        for other in 0..unrelated {
            initialized.record(&local(format!("b{other}")), 8);
            initialized.record(&indexed(&local(format!("b{other}")), 8), 8);
        }
        initialized.record(&start, 16);
        let at = indexed(&start, 8);
        crate::instrumentation::measure_deterministic_work(|| {
            memory.with_object_padding(&at, Some(1), &record())
        })
        .1
    };
    let expected = work(1);
    for unrelated in [16, 256] {
        assert_eq!(work(unrelated), expected, "{unrelated}");
    }
}

#[test]
fn placing_a_written_index_is_bounded() {
    // Each sum uses the last one twice: 2^40 paths over 40 terms.
    let work = |depth: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let (memory, start) = opened(None);
        let mut index = crate::kernel::test_terms::int32_variable(74_000);
        for _ in 0..depth {
            index = crate::kernel::test_terms::int32_add(index.clone(), index);
        }
        let at = start.offset_by_elements(MachineOperandView::Shared(&index), 1);
        let _ = meets(&memory, &at, 1);
        crate::instrumentation::measure_deterministic_work(|| meets(&memory, &at, 1)).1
    };
    let expected = work(10);
    for depth in [20, 40] {
        assert_eq!(work(depth), expected, "{depth}");
    }
}

#[test]
fn a_store_visits_each_name_of_its_object_once() {
    let work = |names: u64, unrelated: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let (mut memory, start) = opened(None);
        let equal = |left: Address, right: Address| {
            Proposition::condition_is(
                StoredConditionTerm::written_pointer_equal(
                    &Pointer::new(left, ProgramType::UInt8.ptr()),
                    &Pointer::new(right, ProgramType::UInt8.ptr()),
                ),
                true,
            )
        };
        let mut assumptions = PureFactContext::new();
        for id in 0..names {
            assumptions =
                assumptions.assume_proposition(equal(parameter(75_000 + id), start.clone()));
        }
        for id in 0..unrelated {
            assumptions = assumptions.assume_proposition(equal(
                parameter(76_000 + 2 * id),
                parameter(76_001 + 2 * id),
            ));
        }
        let gap = start.offset_by_bytes(1);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory.write_padding_under_every_name(&gap, 1, &assumptions);
        });
        assert!(!meets(&memory, &gap, 1));
        work
    };
    let (one, two) = (work(1, 1), work(2, 1));
    for names in [16, 64] {
        assert!(
            work(names, 1) <= one + (two - one) * (names as usize - 1),
            "{names}"
        );
    }
    for unrelated in [16, 256] {
        assert_eq!(work(4, unrelated), work(4, 1), "{unrelated}");
    }
}

#[test]
fn a_bounded_index_is_placed_beside_any_number_of_facts() {
    let work = |count: u32, unrelated: u32, related: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let (memory, start) = opened(Some(count));
        let mut assumptions = between(Some(count as i32), None);
        let at_most = |left: &KernelTerm, right: &KernelTerm| {
            Proposition::condition_is(
                StoredConditionTerm::machine_compare_views(
                    MachineIntegerType::Int32,
                    CompareRelation::LessEqual,
                    [left, right].map(MachineOperandView::Shared),
                ),
                true,
            )
        };
        for other in 0..unrelated {
            let term = crate::kernel::test_terms::int32_variable(76_000 + u64::from(other));
            let zero = crate::kernel::test_terms::int32_literal(0);
            assumptions = assumptions.assume_proposition(at_most(&zero, &term));
        }
        // More upper bounds of the index itself.
        for high in 0..related {
            let index = crate::kernel::test_terms::int32_variable(71_002);
            let high = crate::kernel::test_terms::int32_literal(1 << 20 | high);
            assumptions = assumptions.assume_proposition(at_most(&index, &high));
        }
        let at = indexed(&start, 8).offset_by_bytes(1);
        let (met, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory.may_meet_unwritten_padding(&at, 1, Some(&assumptions))
        });
        assert!(!met);
        work
    };
    let expected = work(1, 1, 1);
    for size in [16, 256] {
        for (count, unrelated, related) in [(size, 1, 1), (1, size, 1), (1, 1, size)] {
            let work = work(count, unrelated, related);
            assert!(
                work <= expected + 8,
                "{count} {unrelated} {related}: {work}"
            );
        }
    }
}

#[test]
fn a_struct_of_many_unknown_values_is_asked_about_in_linear_work() {
    // `fields` values of eight unknown bytes, each before a four-byte field.
    let work = |fields: u32, unrelated: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let spans = (0..fields).map(|field| (12 * field, 8)).collect();
        let padding = ObjectPadding::with_opaque(None, 12 * fields, spans).unwrap();
        let start = parameter(77_000);
        let mut memory = SymbolicMemory::new();
        for id in 0..unrelated {
            memory = memory.with_object_padding(&parameter(78_000 + id), Some(1), &padding);
        }
        memory = memory.with_object_padding(&start, Some(1), &padding);
        let facts = PureFactContext::new();
        crate::instrumentation::measure_deterministic_work(|| {
            for field in 0..fields {
                assert_eq!(padding.claimed_bytes(12 * field, 8), []);
                let plain = padding.claimed_bytes(12 * field + 8, 4);
                assert_eq!(plain, [(12 * field + 8, 4)]);
                let at = start.offset_by_bytes(12 * field + 8);
                assert!(!memory.may_meet_opaque_value(&at, 4, &facts));
                assert!(memory.may_meet_opaque_value(&at, 5, &facts) || field + 1 == fields);
            }
        })
        .1
    };
    let (one, two) = (work(1, 1), work(2, 1));
    for fields in [16, 64, 256] {
        assert!(
            work(fields, 1) <= one + (two - one) * (fields as usize - 1),
            "{fields}"
        );
    }
    for unrelated in [16, 256] {
        assert_eq!(work(4, unrelated), work(4, 1), "{unrelated}");
    }
}

#[test]
fn stores_over_a_recorded_value_leave_no_record() {
    let ty = AlgebraicType::primitive(TypeApplication::new("padding::Eight".into(), vec![]));
    let layout = crate::kernel::ValueLayout {
        size: 8,
        alignment: 4,
    };
    let _layouts = crate::kernel::ValueLayouts::new([(ty.clone(), layout)])
        .unwrap()
        .enter();
    let value = ProgramType::Parameter(TypeParameterName::of(&ty));
    let work = |stores: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let padding = ObjectPadding::with_opaque(None, 12, vec![(0, 8)]).unwrap();
        let start = parameter(79_000);
        let mut memory = SymbolicMemory::new().with_object_padding(&start, None, &padding);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for store in 0..stores {
                memory.open_opaque_value(&start.offset_by_bytes(12 * store), value);
            }
        });
        let held = memory.heap.padded_objects.get(&start).unwrap();
        assert_eq!(held.len(), 1);
        work
    };
    let one = work(1);
    for stores in [16, 64, 256] {
        assert!(work(stores) <= one * stores as usize, "{stores}");
    }
}

#[test]
fn a_store_does_not_walk_the_values_stored_beside_it() {
    let work = |fields: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let start = parameter(80_000);
        let mut memory = SymbolicMemory::new();
        for field in 0..fields {
            memory = stored(&memory, &start, 12 * field, 8);
        }
        let facts = PureFactContext::new();
        crate::instrumentation::measure_deterministic_work(|| {
            memory = stored(&memory, &start, 12 * fields, 8);
            let last = start.offset_by_bytes(12 * fields);
            assert!(memory.may_meet_opaque_value(&last.offset_by_bytes(7), 1, &facts));
            assert!(!memory.may_meet_opaque_value(&last.offset_by_bytes(8), 4, &facts));
        })
        .1
    };
    let few = work(8);
    for fields in [64, 512, 4096] {
        assert!(work(fields) <= few + few / 2, "{fields}");
    }
}

#[test]
fn a_store_reads_the_known_bytes_of_its_own_object_alone() {
    let work = |objects: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let of = |object: u32| parameter(81_000 + u64::from(object));
        let mut memory = SymbolicMemory::new();
        for object in 0..objects {
            memory = stored(&memory, &of(object), 0, 8);
        }
        for object in 0..objects {
            memory = memory.with_known_bytes(&of(object), 8, &facts);
        }
        assert_eq!(memory.heap.known_bytes.len(), objects as usize);
        crate::instrumentation::measure_deterministic_work(|| {
            let last = of(objects - 1);
            let written = memory.clone().with_known_bytes(&last, 8, &facts);
            assert!(!written.may_meet_opaque_value(&last, 8, &facts));
            let replaced = stored(&written, &last, 0, 8);
            assert!(replaced.may_meet_opaque_value(&last, 1, &facts));
        })
        .1
    };
    let few = work(8);
    for objects in [64, 512, 4096] {
        assert!(work(objects) <= few + few / 2, "{objects}");
    }
}

#[test]
fn a_loop_end_asks_only_about_the_values_the_body_stored() {
    let work = |unrelated: u32, stores: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let mut head = SymbolicMemory::new();
        for object in 0..unrelated {
            head = stored(&head, &parameter(83_000 + u64::from(object)), 0, 8);
        }
        let mut end = head.clone();
        for object in 0..stores {
            end = stored(&end, &parameter(82_000 + u64::from(object)), 0, 8);
        }
        assert_eq!(head.unknown_values_since(&head, &facts).count(), 0);
        crate::instrumentation::measure_deterministic_work(|| {
            let new = end.unknown_values_since(&head, &facts).count();
            assert_eq!(new, stores as usize);
        })
        .1
    };
    let few = work(8, 1);
    for unrelated in [64, 512, 4096] {
        assert!(work(unrelated, 1) <= few + few / 2, "{unrelated}");
    }
    for stores in [16, 64, 256] {
        assert!(work(8, stores) <= few * stores as usize, "{stores}");
    }
}
