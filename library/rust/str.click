import click::bytes;

// Rust's string slices, `&str`. A string slice is the built-in wide pointer
// at its own type, `Str` (`design/rust-slice-values.md`, "String slices"):
// its data pointer and its length in bytes, as one value, like a byte slice
// `Slice<uint8>`, but a different type. A Rust sidecar writes the methods
// with Rust's own syntax (`s.len()`, `s.as_ptr()`, `s.as_bytes()`); these
// are what those forms mean. `==` on string slices is identity: the same
// data pointer and the same length. A string slice grants no access.
//
// Rust core method contracts supply utf8::valid for their string inputs.
// A pure retyping of arbitrary bytes supplies no such evidence.
//
// The operations below have no definition in smaller terms: each is a
// component of the built-in value, read in place, or a retyping of it.

// The length in bytes, Rust's `s.len()`.
function len(s: Str) -> uint64;

// The data pointer, Rust's `s.as_ptr()`.
function as_ptr(s: Str) -> uint8*;

// The same bytes as a byte slice, Rust's `s.as_bytes()`: the same data
// pointer and length at the type `Slice<uint8>`.
function as_bytes(s: Str) -> Slice<uint8>;

// The byte slice `v` as a string slice, Rust's
// `core::str::from_utf8_unchecked(v)`: the same data pointer and length at
// the type `Str`. This logical cast does not establish UTF-8 validity.
// `as_bytes(from_utf8_unchecked(v))` is `v`.
function from_utf8_unchecked(v: Slice<uint8>) -> Str;

// Content equality reads the bytes. Logical equality still identifies the slice.
predicate equal(left: Str, right: Str) {
    bytes::same_content(str::as_ptr(left), str::len(left), str::as_ptr(right), str::len(right))
}

predicate trimmed_ascii(s: Str, trimmed: Str) {
    exists (lo: uint64, hi: uint64) {
        lo <= hi and hi <= str::len(s) and
        bytes::ascii_trim(str::as_ptr(s), str::len(s), lo, hi) and
        str::len(trimmed) == hi - lo and str::as_ptr(trimmed) == str::as_ptr(s) + lo
    }
}

predicate starts_with(s: Str, pattern: Str) {
    bytes::starts_with(str::as_ptr(s), str::len(s), str::as_ptr(pattern), str::len(pattern))
}

predicate ends_with(s: Str, pattern: Str) {
    bytes::ends_with(str::as_ptr(s), str::len(s), str::as_ptr(pattern), str::len(pattern))
}

// Strip at most one leading ASCII plus before checking the decimal digits.
function u32_start(s: Str) -> uint64 {
    if str::len(s) > 0u64 and str::as_ptr(s)[0u64] == 43u8 {
        1u64
    } else {
        0u64
    }
}

predicate valid_u32(s: Str) {
    bytes::valid_decimal_u32(str::as_ptr(s) + str::u32_start(s), str::len(s) - str::u32_start(s))
}

function u32_value(s: Str) -> Integer {
    bytes::decimal_value(str::as_ptr(s) + str::u32_start(s), str::len(s) - str::u32_start(s))
}
