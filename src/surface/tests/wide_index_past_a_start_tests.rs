//! A 64-bit index from a pointer past the start of what is owned is bounded
//! with that pointer's distance, in exact bytes.

use crate::surface::verify_c_sources;

fn verdict(c: &str, click: &str) -> Result<(), String> {
    verify_c_sources(
        &format!("verifying \"x.c\";\n{click}"),
        &[(
            "x.c",
            &format!("struct cell {{ int len; int w[4]; int tail; }};\n{c}"),
        )],
    )
    .map(|_| ())
    .map_err(|error| error.to_string())
}

/// `p = <start>; p[i] = 1` or a read, under `held` and `bound`.
fn access(
    [c, click]: [&str; 2],
    start: &str,
    index: [&str; 2],
    held: &str,
    bound: &str,
    write: bool,
) -> Result<(), String> {
    let [c_index, index] = index;
    let access = if write {
        "p[i] = 1; return 0;"
    } else {
        "return p[i] == p[i] ? 0 : 0;"
    };
    let held = if write {
        held.to_string()
    } else {
        held.replace("owns", "views")
    };
    verdict(
        &format!("int f({c} *a, {c_index} i) {{ {c} *p = {start}; {access} }}"),
        &format!(
            "int32 f({click}* a, {index} i) {{ {held}; requires {bound}; ensures result == 0; }}"
        ),
    )
}

const UNSIGNED: [&str; 2] = ["unsigned long", "uint64"];
#[cfg(not(feature = "fast-gate"))]
const SIGNED: [&str; 2] = ["long", "int64"];

#[test]
fn a_wide_index_from_the_second_element_stays_in_the_array() {
    for (bound, holds) in [("i < 5u64", true), ("i < 6u64", false)] {
        let checked = access(
            ["int", "int32"],
            "a + 1",
            UNSIGNED,
            "owns a[0..6]",
            bound,
            true,
        );
        assert_eq!(checked.is_ok(), holds, "{bound}: {checked:?}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 9.9s in the parallel gate"]
fn a_wide_index_from_any_start_is_held_to_the_owned_elements() {
    let mut wrong = Vec::new();
    for (ty, size) in [
        (["unsigned char", "uint8"], 1u128),
        (["short", "int16"], 2),
        (["int", "int32"], 4),
        (["long", "int64"], 8),
    ] {
        let wrapped = (1u128 << 64) / size;
        let equals = |value: u128| format!("i == {value}u64");
        let mut cases = vec![
            (
                UNSIGNED,
                "a + 1",
                "owns a[0..6]",
                "i < 5u64".to_string(),
                true,
            ),
            (
                UNSIGNED,
                "a + 1",
                "owns a[0..6]",
                "i < 6u64".to_string(),
                false,
            ),
            (
                UNSIGNED,
                "a + 1",
                "owns a[0..6]",
                "0 == 0".to_string(),
                false,
            ),
            (UNSIGNED, "a + 1", "owns a[0..6]", equals(4294967296), false),
            (
                UNSIGNED,
                "a + 1",
                "owns a[0..6]",
                equals(u64::MAX.into()),
                false,
            ),
            (
                UNSIGNED,
                "a + 1",
                "owns a[0..6]",
                equals((1 << 63) / size),
                false,
            ),
            // Owned from the second element: `p[i]` starts there too.
            (
                UNSIGNED,
                "a + 1",
                "owns a[1..6]",
                "i < 5u64".to_string(),
                true,
            ),
            (
                UNSIGNED,
                "a + 1",
                "owns a[2..6]",
                "i < 4u64".to_string(),
                false,
            ),
            (
                SIGNED,
                "a + 1",
                "owns a[0..6]",
                "0i64 - 1i64 <= i and i < 5i64".to_string(),
                true,
            ),
            (
                SIGNED,
                "a + 1",
                "owns a[0..6]",
                "0i64 - 2i64 <= i and i < 5i64".to_string(),
                false,
            ),
            (
                SIGNED,
                "a + 1",
                "owns a[0..6]",
                "i < 5i64".to_string(),
                false,
            ),
            (
                SIGNED,
                "a + 1",
                "owns a[0..6]",
                "0i64 <= i".to_string(),
                false,
            ),
            (
                SIGNED,
                "a + 1",
                "owns a[0..6]",
                "i == 0i64 - 4294967296i64".to_string(),
                false,
            ),
            (
                SIGNED,
                "a + 1",
                "owns a[0..6]",
                "i == 0i64 - 9223372036854775807i64 - 1i64".to_string(),
                false,
            ),
        ];
        if size > 1 {
            // The byte distance is zero as a 64-bit word.
            cases.push((UNSIGNED, "a + 1", "owns a[0..6]", equals(wrapped), false));
            cases.push((
                UNSIGNED,
                "a + 1",
                "owns a[0..6]",
                equals(wrapped - 1),
                false,
            ));
        }
        for (index, start, held, bound, holds) in cases {
            for write in [true, false] {
                let checked = access(ty, start, index, held, &bound, write);
                if checked.is_ok() != holds {
                    wrong.push(format!(
                        "{ty:?} {start} {held} {bound} {write}: {checked:?}"
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// Owning the whole struct does not let a member's pointer leave the member.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.8s in the parallel gate"]
fn a_wide_index_stays_in_a_member_of_an_owned_struct() {
    let mut wrong = Vec::new();
    for (body, bound, holds) in [
        ("s->w[i] = 1;", "i < 4u64", true),
        ("s->w[i] = 1;", "i < 5u64", false),
        ("s->w[i] = 1;", "i == 4611686018427387904u64", false),
        ("s->w[i] = 1;", "i == 18446744073709551615u64", false),
        ("int *p = s->w + 1; p[i] = 1;", "i < 3u64", true),
        ("int *p = s->w + 1; p[i] = 1;", "i < 4u64", false),
        ("int *p = &s->len; p[i] = 1;", "i < 1u64", true),
        ("int *p = &s->len; p[i] = 1;", "i < 2u64", false),
        ("int *p = &s->len; p[i] = 1;", "i == 1u64", false),
    ] {
        for (c, requires) in [("struct cell *s", "owns *s; "), ("", "")] {
            let (local, click) = if c.is_empty() {
                ("struct cell c; struct cell *s = &c; ", "uint64 i")
            } else {
                ("", "struct cell* s, uint64 i")
            };
            let comma = if c.is_empty() { "" } else { ", " };
            let checked = verdict(
                &format!("void f({c}{comma}unsigned long i) {{ {local}{body} }}"),
                &format!("void f({click}) {{ {requires}requires {bound}; ensures 0 == 0; }}"),
            );
            if checked.is_ok() != holds {
                wrong.push(format!("{c} {body} {bound}: {checked:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// The recorded bounds of a symbolic end hold the index in range.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3.8s in the parallel gate"]
fn a_wide_index_stays_below_the_least_end_of_the_array() {
    let mut wrong = Vec::new();
    for (held, bound, holds) in [
        ("a[0..n]", "n >= 6 and i < 5u64", true),
        ("a[0..n]", "n >= 6 and i < 6u64", false),
        ("a[0..n]", "n >= 5 and i < 5u64", false),
        ("a[0..n]", "0 <= n and n <= 6 and i < 5u64", false),
        ("a[0..n]", "i < 5u64", false),
        ("a[n..6]", "0 <= n and n <= 1 and i < 5u64", true),
        ("a[n..6]", "0 <= n and n <= 2 and i < 5u64", false),
        ("a[n..6]", "0 <= n and i < 5u64", false),
        ("a[0..(n as uint64)]", "n >= 6 and i < 5u64", true),
        ("a[0..(n as uint64)]", "n >= 5 and i < 5u64", false),
    ] {
        let checked = verdict(
            "int f(int *a, unsigned long i, int n) { int *p = a + 1; p[i] = 1; return 0; }",
            &format!(
                "int32 f(int32* a, uint64 i, int32 n) {{ owns {held}; requires {bound}; ensures result == 0; }}"
            ),
        );
        if checked.is_ok() != holds {
            wrong.push(format!("{held} {bound}: {checked:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}
