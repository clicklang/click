//! A 64-bit or unsigned index into an array inside a struct is bounded in its
//! own type. Each refused program differs from an accepted one in its bound.

use crate::surface::verify_c_sources;

const DECLARATIONS: &str = "struct pair { long a; long b; };
struct cell { int len; unsigned char b[4]; short h[4]; int w[4]; long l[4]; struct pair p[4]; int m[2][4]; int tail; };
";

fn verdict(c: &str, click: &str) -> Result<(), String> {
    verify_c_sources(
        &format!("verifying \"x.c\";\n{click}"),
        &[("x.c", &format!("{DECLARATIONS}{c}"))],
    )
    .map(|_| ())
    .map_err(|error| error.to_string())
}

/// `f` forms `place`, through its parameter or in a local.
fn form(place: &str, c_index: &str, index: &str, bound: &str, local: bool) -> Result<(), String> {
    if local {
        verdict(
            &format!(
                "int f({c_index} i) {{ struct cell c; struct cell *s = &c; void *t = {place}; return 0; }}"
            ),
            &format!("int32 f({index} i) {{ requires {bound}; ensures result == 0; }}"),
        )
    } else {
        verdict(
            &format!("int f(struct cell *s, {c_index} i) {{ void *t = {place}; return 0; }}"),
            &format!(
                "int32 f(struct cell* s, {index} i) {{ views *s; requires {bound}; ensures result == 0; }}"
            ),
        )
    }
}

/// A place in an array of four elements, with the element's size.
#[cfg(not(feature = "fast-gate"))]
const PLACES: [(&str, u64); 6] = [
    ("s->b + i", 1),
    ("s->h + i", 2),
    ("s->w + i", 4),
    ("s->l + i", 8),
    ("s->p + i", 16),
    ("&s->m[1][i]", 4),
];

fn assert_formed(local: bool, cases: &[(&str, bool)]) {
    for &(bound, holds) in cases {
        let formed = form("s->w + i", "unsigned long", "uint64", bound, local);
        assert_eq!(formed.is_ok(), holds, "{bound}: {formed:?}");
    }
}

#[test]
fn a_wide_index_is_bounded_by_a_parameters_member_array() {
    assert_formed(false, &[("i <= 4u64", true), ("i <= 5u64", false)]);
}

#[test]
fn a_wide_index_is_bounded_by_a_locals_member_array() {
    assert_formed(true, &[("i <= 4u64", true), ("i <= 5u64", false)]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3.6s in the parallel gate"]
fn a_wide_index_reaches_every_place_in_a_member_array() {
    let mut failures = Vec::new();
    for (place, _) in PLACES {
        for local in [false, true] {
            for (c, click, bound) in [
                ("unsigned long", "uint64", "i <= 4u64"),
                ("unsigned int", "uint32", "i <= 4u32"),
                ("long", "int64", "0i64 <= i and i <= 4i64"),
            ] {
                // `&a[i]` names an element, `a + i` also the end.
                let bound = if place.starts_with('&') {
                    bound.replace("i <= 4", "i < 4")
                } else {
                    bound.to_string()
                };
                if let Err(error) = form(place, c, click, &bound, local) {
                    failures.push(format!("{place} {click} local={local}: {error}"));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 7.9s in the parallel gate"]
fn a_wide_index_past_a_member_array_is_refused() {
    let mut wrong = Vec::new();
    for (place, size) in PLACES {
        for local in [false, true] {
            // `i * size` is 2^63, or 2^64 which is zero as a machine word.
            let mut cases = vec![(
                "unsigned long",
                "uint64",
                format!("i == {}u64", (1u64 << 63) / size),
            )];
            if size > 1 {
                let wrapped = (1u128 << 64) / u128::from(size);
                cases.push(("unsigned long", "uint64", format!("i == {wrapped}u64")));
            }
            cases.push(("unsigned int", "uint32", "i <= 5u32".to_string()));
            if place == "s->w + i" {
                cases.extend(
                    [
                        ("unsigned long", "uint64", "0 == 0"),
                        ("unsigned long", "uint64", "i <= 5u64"),
                        ("unsigned long", "uint64", "i == 4294967296u64"),
                        ("unsigned long", "uint64", "i == 18446744073709551615u64"),
                        ("unsigned int", "uint32", "0 == 0"),
                        ("unsigned int", "uint32", "i == 4294967295u32"),
                        ("long", "int64", "i <= 4i64"),
                        ("long", "int64", "0i64 <= i"),
                        ("long", "int64", "i == 0i64 - 1i64"),
                        ("long", "int64", "i == 4294967296i64"),
                    ]
                    .map(|(c, click, bound)| (c, click, bound.to_string())),
                );
            }
            for (c, click, bound) in cases {
                let case = format!("{place} {click} {bound} local={local}");
                match form(place, c, click, &bound, local) {
                    Ok(()) => wrong.push(format!("{case}: accepted")),
                    // A product that overflows is refused as one.
                    Err(error)
                        if !(error.contains("subobject")
                            || error.contains("pointer arithmetic")
                            || error.contains("signed overflow")) =>
                    {
                        wrong.push(format!("{case}: {error}"));
                    }
                    Err(_) => {}
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// `p + (long)i` steps by the converted index, from a place inside the array.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 6.7s in the parallel gate"]
fn a_converted_index_stays_in_a_member_array() {
    for member in ["s->w", "s->p"] {
        for local in [false, true] {
            let place = format!("{member} + 1 + (long)i");
            let form = |bound| form(&place, "unsigned long", "uint64", bound, local);
            form("i <= 3u64").unwrap();
            for bound in ["i <= 4u64", "0 == 0"] {
                let error = form(bound).unwrap_err();
                assert!(
                    error.contains("pointer arithmetic") || error.contains("signed overflow"),
                    "{place} {bound} local={local}: {error}"
                );
            }
        }
    }
}

/// Reads and writes of an element, in straight code, under a test and in a
/// loop, each with the same program one element too far.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.0s in the parallel gate"]
fn a_wide_index_accesses_only_the_elements_of_a_member_array() {
    let read = "int f(struct cell *s, unsigned long i) { return s->w[i]; }";
    let write = "void f(struct cell *s, unsigned long i) { s->w[i] = 1; }";
    for (bound, holds) in [
        ("i < 4u64", true),
        ("i < 5u64", false),
        ("i == 4u64", false),
    ] {
        let click = |ty: &str, clause: &str| {
            format!(
                "{ty} f(struct cell* s, uint64 i) {{ {clause} s->w[0..4]; requires {bound}; ensures 0 == 0; }}"
            )
        };
        assert_eq!(
            verdict(read, &click("int32", "views")).is_ok(),
            holds,
            "{bound}"
        );
        assert_eq!(
            verdict(write, &click("void", "owns")).is_ok(),
            holds,
            "{bound}"
        );
    }
    for (last, holds) in [(4, true), (5, false)] {
        let c = format!(
            "int f(struct cell *s, unsigned long i) {{ if (i < {last}) return s->w[i]; return 0; }}"
        );
        let click = "int32 f(struct cell* s, uint64 i) { views s->w[0..4]; ensures 0 == 0; }";
        assert_eq!(verdict(&c, click).is_ok(), holds, "branch {last}");
        let c = format!(
            "int f(struct cell *s) {{ int t = 0; for (unsigned long i = 0; i < {last}; i++) {{ t = s->w[i]; }} return t; }}"
        );
        let click = format!(
            "int32 f(struct cell* s) {{ views s->w[0..4]; ensures 0 == 0; }} by {{
                step_until(loop(0).entry);
                loop {{ invariant i <= {last}u64; decreases {last}u64 - i; }}
                step_until(function.exit);
                close();
            }}"
        );
        assert_eq!(verdict(&c, &click).is_ok(), holds, "loop {last}");
    }
}
