// Scaling tests of `src/languages/c/tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::int32_literal_value;

/// A static-storage array's initializer is held as what it wrote, whatever
/// the array's declared length: a tentative definition lists no element, a
/// partial or designated initializer (one- or multidimensional, file-scope
/// or static local) lists the elements it names, and lowering to the kernel
/// costs those elements. Every array used to hold, copy and lower one
/// expression per declared element, so four million-element arrays cost
/// seconds before verification began.
#[test]
fn c_static_array_initializers_cost_what_they_write_whatever_the_length() {
    let samples = [100u32, 10_000, 1_000_000].map(|length| {
        let _session = crate::kernel::VerificationSession::enter();
        let source = format!(
            "int32 buf[{length}];
            int32 table[{length}] = {{1, 2, [{last}] = 7}};
            static int32 grid[{rows}][10] = {{{{4}}, {{5, 6}}}};
            int32 read() {{
                static uint8 counts[{length}] = {{[7] = 5}};
                return buf[0] + table[0] + grid[0][0] + counts[7];
            }}",
            last = length - 1,
            rows = length / 10,
        );
        let functions = syntax::parse_functions(&source).expect("large arrays should parse");
        let function = &functions[0];
        let written = |initializer: &syntax::CArrayInitializer| {
            assert_eq!(initializer.length(), length);
            initializer.elements().to_vec()
        };
        let arrays = function.global_arrays();
        let listed = [
            written(arrays["buf"].initializer().expect("tentative storage")),
            written(arrays["table"].initializer().expect("definition")),
            written(arrays["grid"].initializer().expect("definition")),
            written(
                function
                    .static_arrays()
                    .values()
                    .next()
                    .expect("static array")
                    .initializer(),
            ),
        ];
        let (kernel, work) =
            crate::instrumentation::measure_deterministic_work(|| function.to_kernel_function());
        let kernel_listed = kernel
            .global_arrays()
            .iter()
            .map(|array| array.initial_values().explicit_elements().len())
            .chain(
                kernel
                    .static_arrays()
                    .iter()
                    .map(|array| array.initial_values().explicit_elements().len()),
            )
            .collect::<Vec<_>>();
        let table = kernel
            .global_arrays()
            .iter()
            .find(|array| array.name() == "table")
            .expect("kernel table")
            .initial_values();
        assert_eq!(
            [
                table.value_at(1),
                table.value_at(2),
                table.value_at(length - 1)
            ],
            [
                &int32_literal_value(2),
                &int32_literal_value(0),
                &int32_literal_value(7)
            ],
            "[{length}] table contents"
        );
        (length, listed, kernel_listed, work)
    });
    let (_, listed, kernel_listed, work) = &samples[0];
    assert_eq!(
        listed,
        &[
            vec![],
            vec![
                (0, syntax::CExpression::Int32Literal(1)),
                (1, syntax::CExpression::Int32Literal(2)),
                (99, syntax::CExpression::Int32Literal(7)),
            ],
            vec![
                (0, syntax::CExpression::Int32Literal(4)),
                (10, syntax::CExpression::Int32Literal(5)),
                (11, syntax::CExpression::Int32Literal(6)),
            ],
            vec![(7, syntax::CExpression::UInt32Literal(5))],
        ]
    );
    assert!(
        samples.iter().all(|sample| {
            sample
                .1
                .iter()
                .map(Vec::len)
                .eq(listed.iter().map(Vec::len))
                && (&sample.2, sample.3) == (kernel_listed, *work)
        }),
        "an initializer's representation or lowering depends on its array's length \
         (length, written elements, kernel elements, lowering work): {samples:?}"
    );
}

/// An array of structs at file scope or `static`, and an automatic scalar or
/// struct array declared with an initializer, cost what their initializers
/// write, not their declared length: the static arrays list their written
/// fields, an automatic array's declaration carries one zero fill and is
/// followed only by the stores of the elements its initializer writes, and
/// lowering does the same work whatever the length. An automatic array
/// declared without an initializer carries no zero fill.
#[test]
fn c_aggregate_and_automatic_array_initializers_cost_what_they_write_whatever_the_length() {
    let samples = [100u32, 10_000, 1_000_000].map(|length| {
        let source = format!(
            "struct node {{
                int32 key;
                struct node *next;
            }};
            struct node pool[{length}] = {{[3] = {{5}}}};
            int32 read() {{
                static struct node slots[{length}];
                int32 buf[{length}] = {{1, 0, 3}};
                int32 inferred[][{length}] = {{{{1}}, {{2}}}};
                unsigned int unsigned_buf[{length}] = {{1u, 0u, 3u}};
                struct node items[{length}] = {{{{4}}, {{0}}}};
                int32 scratch[{length}];
                scratch[0] = 1;
                return pool[3].key + slots[0].key + buf[2] + items[0].key + scratch[0];
            }}"
        );
        let functions = syntax::parse_functions(&source).expect("large arrays should parse");
        let function = &functions[0];
        let pool = function.global_aggregate_arrays()["pool"]
            .initializer()
            .expect("definition")
            .len();
        let slots = function
            .static_aggregate_arrays()
            .values()
            .next()
            .expect("static aggregate array")
            .initializer()
            .len();
        let mut zero_filled = Vec::new();
        let mut pending = vec![function.body()];
        while let Some(statement) = pending.pop() {
            match statement {
                syntax::CStatement::Seq(first, second) => {
                    pending.push(first);
                    pending.push(second);
                }
                syntax::CStatement::Declare {
                    name, zero_fill, ..
                } => zero_filled.push((name.source_name().to_owned(), zero_fill.is_some())),
                _ => {}
            }
        }
        zero_filled.sort();
        let statements = c_statement_count(function.body());
        let (_, work) =
            crate::instrumentation::measure_deterministic_work(|| function.to_kernel_function());
        (length, pool, slots, zero_filled, statements, work)
    });
    let (_, pool, slots, zero_filled, statements, work) = &samples[0];
    assert_eq!((*pool, *slots), (1, 0), "only pool[3].key is listed");
    assert_eq!(
        zero_filled,
        &[
            ("buf".to_string(), true),
            ("inferred".to_string(), true),
            ("items".to_string(), true),
            ("scratch".to_string(), false),
            ("unsigned_buf".to_string(), true),
        ],
        "an automatic array zero-fills exactly when it has an initializer"
    );
    assert!(
        samples
            .iter()
            .all(|sample| (sample.1, sample.2, &sample.3, sample.4, sample.5)
                == (*pool, *slots, zero_filled, *statements, *work)),
        "an initializer's representation or lowering depends on its array's length \
         (length, pool fields, slots fields, zero fills, body statements, lowering work): \
         {samples:?}"
    );
}

#[test]
fn scalar_call_assignments_lower_to_linear_explicit_operations() {
    let mut samples = Vec::new();
    for count in [16, 64, 256] {
        let source = format!(
            "int32 caller() {{ int32 x; {} return x; }}",
            "x = other();".repeat(count),
        );
        let (function, work) = crate::instrumentation::measure_deterministic_work(|| {
            let function = syntax::parse_function(&source).expect("scalar calls parse");
            let _kernel = function.to_kernel_function();
            function
        });
        let mut pending = vec![function.body()];
        let mut calls = 0;
        let mut assignments = 0;
        while let Some(statement) = pending.pop() {
            match statement {
                syntax::CStatement::Seq(left, right) => {
                    pending.push(left);
                    pending.push(right);
                }
                syntax::CStatement::CallResult { .. } => calls += 1,
                syntax::CStatement::Assign { .. } => assignments += 1,
                _ => {}
            }
        }
        assert_eq!((calls, assignments), (count, count));
        assert!(work > 0);
        samples.push(work);
    }
    // Each size quadruples its explicit calls and assignments. Leave room
    // for indexing, but reject quadratic growth in retained results/history.
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] * 6),
        "{samples:?}"
    );
}

#[test]
fn aggregate_call_assignments_lower_to_linear_explicit_operations() {
    for declaration in ["struct pair make();", ""] {
        let mut samples = Vec::new();
        for count in [16, 64, 256] {
            let source = format!(
                "struct pair {{ int32 x; int32 y; }}; {declaration}
             int32 caller() {{ struct pair p; {} return p.x; }}",
                "p = make();".repeat(count),
            );
            let (functions, work) = crate::instrumentation::measure_deterministic_work(|| {
                let functions = syntax::parse_functions(&source).expect("aggregate calls parse");
                let _kernel = functions[0].to_kernel_function();
                functions
            });
            let mut pending = vec![functions[0].body()];
            let (mut calls, mut copies) = (0, 0);
            while let Some(statement) = pending.pop() {
                match statement {
                    syntax::CStatement::Seq(left, right) => {
                        pending.push(left);
                        pending.push(right);
                    }
                    syntax::CStatement::CallResult { .. } => calls += 1,
                    syntax::CStatement::AggregateCopy { .. } => copies += 1,
                    _ => {}
                }
            }
            assert_eq!((calls, copies), (count, count));
            assert!(work > 0);
            samples.push(work);
        }
        assert!(
            samples.windows(2).all(|pair| pair[1] <= pair[0] * 6),
            "{samples:?}"
        );
    }
}

/// Each loop is scanned for the addresses it takes up to its own end, and a
/// label only up to the last `goto` back to it.
#[test]
fn scans_for_addresses_taken_in_loops_read_each_token_once() {
    let source = |statement: &str, count: usize| {
        let body = (0..count)
            .map(|index| statement.replace('@', &index.to_string()))
            .collect::<String>();
        format!("int f(int x) {{ int i = 0; {body} return i; }}")
    };
    for statement in [
        "while (i < 1) i++;",
        "for (i = 0; i < 1; i++) if (x) i = 1; else i = 2;",
        "do i++; while (i < 1);",
        "while (i < 1) { i++; }",
        "if (x) goto l@; i = 1; l@: i = 2;",
    ] {
        let work = [32usize, 64, 128].map(|count| {
            let source = source(statement, count);
            let (parsed, work) = crate::instrumentation::measure_deterministic_work(|| {
                syntax::parse_function(&source)
            });
            parsed.unwrap();
            work
        });
        assert!(
            work[2] - work[1] <= 2 * (work[1] - work[0]) + 64,
            "{statement}: {work:?}"
        );
    }
}

/// A nested loop finds its end and its addresses in the body's index. An
/// address is looked at once for each loop around it, and nothing else is.
#[test]
fn nested_loops_do_not_rescan_their_bodies() {
    // Build the lazy C prototype catalog before the first measurement.
    // Its one-time type interning cost is independent of the loop body.
    let _ = syntax::library_contract_module_named("malloc");
    let work = |depth: usize, statements: usize| {
        let source = format!(
            "int f(int x) {{ int i = 0; {} {} {} return i; }}",
            "while (i < 1) {".repeat(depth),
            "i = i + 1;".repeat(statements),
            "}".repeat(depth),
        );
        let (parsed, work) =
            crate::instrumentation::measure_deterministic_work(|| syntax::parse_function(&source));
        parsed.unwrap();
        work
    };
    // The first parse in a process also builds the library name table.
    work(1, 1);
    // The cost of 256 more innermost statements must not depend on depth.
    let added = [4usize, 8, 16].map(|depth| work(depth, 320) - work(depth, 64));
    assert_eq!(added, [added[0]; 3]);
}

/// Each initializer is compared with what the whole list updates, not with
/// every other initializer.
#[test]
fn initializer_lists_check_the_order_of_their_effects_in_linear_work() {
    for element in ["x@++", "id(x@)", "x@"] {
        let work = [32usize, 64, 128].map(|count| {
            let repeated = |text: &str| {
                (0..count)
                    .map(|index| text.replace('@', &index.to_string()))
                    .collect::<String>()
            };
            let source = format!(
                "int id(int a) {{ return a; }} int f(void) {{ {} int y = 0; int a[{}] = {{ {} y++ }}; return a[0]; }}",
                repeated("int x@ = 1; "),
                count + 1,
                repeated(&format!("{element}, ")),
            );
            let (parsed, work) = crate::instrumentation::measure_deterministic_work(|| {
                syntax::parse_functions(&source)
            });
            parsed.unwrap();
            work
        });
        assert!(work[0] >= 32, "{element}: {work:?}");
        assert!(
            work[2] - work[1] <= 2 * (work[1] - work[0]) + 64,
            "{element}: {work:?}"
        );
    }
}

/// A statement's update is compared with its own target only.
#[test]
fn updates_beside_an_assignment_add_the_same_work_per_statement() {
    for statement in ["x = i++ + 1; ", "a[g++] = 4; ", "x = i++ ? 1 : 2; "] {
        let work = [32usize, 64, 128].map(|count| {
            let source = format!(
                "int g; int f(void) {{ int x = 0; int i = 0; int a[4]; {} return x; }}",
                statement.repeat(count),
            );
            let (parsed, work) = crate::instrumentation::measure_deterministic_work(|| {
                syntax::parse_functions(&source)
            });
            parsed.unwrap();
            work
        });
        assert!(
            work[2] - work[1] <= 2 * (work[1] - work[0]) + 64,
            "{statement}: {work:?}"
        );
    }
}
