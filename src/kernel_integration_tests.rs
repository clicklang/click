//! Regressions that cross the kernel boundary. Parsing, rendering and full
//! verification belong here. The kernel supplies the typed fixtures and
//! checks that require access to its private representations.

use crate::kernel::fact_stability::capture;
use crate::kernel::{VerificationSession, test_terms};

// The kernel dependency of this test binary is built without cfg(test).
// Its discovery checks must still see the operation entered by Surface.
#[test]
#[should_panic(expected = "entered discovery proves")]
fn surface_operation_forbids_kernel_discovery() {
    use crate::kernel::search::{FastOperationScope, ProofSearch};
    use crate::kernel::{Proposition, PureFactContext, StoredConditionTerm};

    let _scope = FastOperationScope::enter("surface operation");
    ProofSearch::proves(
        &PureFactContext::new(),
        &Proposition::condition_is(StoredConditionTerm::constant(true), true),
    );
}

#[test]
fn interface_types_remain_compact() {
    assert!(std::mem::size_of::<crate::languages::interface::InterfaceType>() <= 16);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn a_proposition_lowered_without_consulting_facts_is_stable() {
    let c = "int32 id(int32 x) { return x; }";
    let click = r#"verifying "f.c";

int32 id(int32 x) {
    requires 0 <= x and x <= 10;
    ensures result == x;
} by {
    have x <= 10;
    step_until(function.exit);
    close();
}
"#;
    let lines = capture(|| {
        crate::surface::verify_c_sources(click, &[("f.c", c)]).unwrap();
    });
    assert!(lines.is_empty(), "{lines:#?}");
}

const TABLE_C: &str = "const int32 values[4] = {1, 2, 3, 4};
int32 g(int32 x) {
    int32 r = 0;
    if (0 <= x && x < 4) {
        r = values[x];
    }
    return r;
}";
const TABLE_CLICK: &str = r#"verifying "t.c";

int32 g(int32 x) {
    ensures result >= 0;
    ensures result <= 4;
}
"#;

/// The guard `0 <= x < 4` keeps the read of `values[x]` to the table's
/// four cells. Checking the read under the audit charges the observed
/// proof nothing and leaves no name behind: the verdict and the
/// deterministic work are the same with the audit on as off. Debug
/// builds also assert, per read, that the shadow left every load
/// registry and the program-point sequence as it found them.
#[test]
#[ignore = "nightly: 1.8s"]
fn auditing_a_guarded_table_read_leaves_the_proof_unchanged() {
    let verify = || crate::surface::verify_c_sources(TABLE_CLICK, &[("t.c", TABLE_C)]).is_ok();
    verify();
    let (off, off_work) = crate::instrumentation::measure_deterministic_work(verify);
    let mut on = false;
    let (_, on_work) =
        crate::instrumentation::measure_deterministic_work(|| capture(|| on = verify()));
    assert!(off);
    assert_eq!(on, off);
    assert_eq!(on_work, off_work);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.9s in the parallel gate"]
fn false_quantified_frame_does_not_exhaust_a_small_load_registry() {
    crate::kernel::with_load_variable_registry_capacity(1000, || {
        let source = "verifying \"probe.c\"; int32 untouched_element(int32* a) { owns a[0..1000000]; ensures result == old(a[2]); ensures (0..1000000).all(|k| { a[k] == old(a[k]) }); }";
        let c = "int32 untouched_element(int32* a) { unsigned char* b; b = (unsigned char*)(void*) a; b[5] = 7; return a[2]; }";
        let error = crate::surface::verify_c_sources(source, &[("probe.c", c)])
            .expect_err("the whole range is changed");
        assert!(error.message().contains(".all"), "{}", error.message());
    });
}

/// A fully listed static table stores element 0 as a cell like its
/// siblings. The C front end gives the element type's zero as its default,
/// never its first element's value, so no element leaves the list to be
/// seeded as a constant run of which it is the only live slot.
#[test]
fn a_fully_listed_static_table_stores_element_zero_as_a_cell_like_its_siblings() {
    let _session = VerificationSession::enter();
    let functions = crate::languages::c::syntax::parse_functions(
        "char unit(int i) { static const char *const units[] = { \"a\", \"k\", \"M\" }; \
                            return units[i][0]; }",
    )
    .expect("a static string table should parse");
    let function = functions[0].to_kernel_function();
    test_terms::assert_static_table_cells(&function);
}

#[test]
fn static_array_addresses_do_not_require_the_callee_local_bindings() {
    let _session = VerificationSession::enter();
    let functions = crate::languages::c::syntax::parse_functions_for_source(
        "int32 scalar(void) { static int32 values[2]; return values[0]; } \
         struct cell { int32 value; }; \
         int32 aggregate(void) { static struct cell values[2]; return values[0].value; }",
        "statics.c",
    )
    .unwrap();
    for function in &functions {
        let binding = function
            .static_arrays()
            .values()
            .next()
            .map(|object| object.kernel_name())
            .or_else(|| {
                function
                    .static_aggregate_arrays()
                    .values()
                    .next()
                    .map(|object| object.kernel_name())
            })
            .unwrap();
        test_terms::assert_static_array_decay(binding);
    }
}

#[test]
fn recovered_wide_word_uses_current_equality_closure() {
    let _session = VerificationSession::enter();
    let diagnostic = test_terms::recovered_wide_word_diagnostic();
    let mut labels = crate::surface::proof_diagnostics::render::MemoryStateLabels::ambient();
    let rendered =
        crate::surface::proof_diagnostics::render::render_read_resolution(&diagnostic, &mut labels);
    assert!(rendered.contains("recovered word equality:"), "{rendered}");
    assert!(
        rendered.contains("equality check: not proved"),
        "{rendered}"
    );
    assert!(rendered.contains("producer source: state#"), "{rendered}");
    assert!(!rendered.contains("…"), "{rendered}");
}

#[test]
fn direct_loop_guard_has_the_existing_conditional_clause_spelling() {
    let (top, owned) = test_terms::direct_loop_guard_clause();
    let mut labels = crate::surface::proof_diagnostics::render::MemoryStateLabels::with_state(
        crate::surface::ParameterBinding::default(),
        &top,
    );
    let source = crate::surface::proof_diagnostics::render::render_resource_fact_spelled(
        &owned,
        &mut labels,
    );
    assert!(source.starts_with("if "), "{source}");
    assert!(source.contains("owns mutex_guard("), "{source}");
    let sidecar =
        format!("void example(int32* mutex) {{ ensures true; }} by {{ loop {{ {source} }} }}");
    crate::surface::parse(&sidecar)
        .expect("the typed carrier uses the existing conditional clause syntax");
    assert!(
        !source.contains("$conditional") && !source.contains("active"),
        "{source}"
    );
}
