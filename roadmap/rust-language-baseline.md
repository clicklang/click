# A Rust language baseline that ordinary small crates meet

Soundness: incomplete. Click refuses owned strings
and calls through standard comparison and cloning bounds.
No false acceptance is known.

## Ruling and scope

Maintainer direction, 2026-11-24: launch needs a minimum Rust language and
standard-library baseline alongside
[frontend installation](../design/supporting-more-languages.md#frontend-release-checks)
and [dependency interfaces](../design/rust-charon-assessment.md#dependency-interfaces).
A Rust user's first function often takes a `&str`. A dependency's API
often involves strings, generics or traits.

The target is a small, ordinary crate: safe Rust, `panic=abort`, no
concurrency, no floats. The [pointer model](../design/pointer-model.md#rust-raw-pointers)
describes the constraints on unsafe Rust.
Broader coverage beyond this baseline stays post-launch, as described in the
[Rust reference](../docs/reference/rust.md).

## Today

The [coverage matrix](../docs/reference/coverage.md) and the
[Rust reference](../docs/reference/rust.md#supported-semantics) give the
current subset: integer scalars except 128-bit, `bool`, structs, enums and
`match`, `Option`, `Result`, `Box`, slices, fixed arrays, `Vec`, loops over
ranges, slices and a few iterators, closures and trait objects of scalars,
crate traits and a subset of generic functions and types. Generic code
can already use `Copy`, supported `Fn` bounds and crate trait contracts.
The standard comparison and cloning operations in requirement 2 remain open.

[String slices](../docs/reference/rust.md#string-slices) work as parameters
and return values. The contracts in `library/rust/str.interface.click`
cover `len`, `is_empty`, `as_bytes`, `is_ascii`, `is_char_boundary` and shared
string equality. These calls state UTF-8 validity for their string inputs.
String literals provide their exact UTF-8 bytes. Rust `split_at` and string range
indexing check UTF-8 boundaries.

Owned `String` depends on [borrowing an owned range](../design/abstract-types.md#borrowing-an-owned-range).
First verify `Vec<u8>::as_slice` from the owner's resources and recover the
updated contents after a mutable borrow. Reuse that support for `String`
with its UTF-8 invariant. This step can precede support for elements that
own resources themselves.

## Requirements

1. **`&str` and `String`.** Follow the [library-interface
   rule](../docs/concepts/library-interfaces.md): `str` and `String` are
   library types with interfaces in `library/rust/`. Model their contents
   as finite byte sequences and preserve the backing storage identity
   when borrowing from an unchanged owner. The interface guarantees UTF-8
   validity for the bytes of each `str` and `String`. Support string literals,
   `len`, `is_empty`, `as_bytes` and equality. For owned strings, support
   `String::new`, `String::from(&str)`, `push_str`, `push` of an ASCII `char`,
   `as_str` and borrowing a `String` as `&str`. Moves and drops follow the
   same rules as for `Vec`. Methods that split at a byte index owe Rust's
   char-boundary panic check.
2. **Generics with standard trait bounds.** A generic function or impl whose
   type parameters are bound by `PartialEq`, `Eq`, `PartialOrd`, `Ord` or
   `Clone` verifies once for every type, as `Copy`-bound generics do today,
   with each bound's methods reached through its core trait's interface. An
   instance at a supported type checks its call sites against that interface.
3. **Standard-library calls a small crate makes.** Use the regression
   crate below and the [registry example](../tests/fixtures/rust-registry)
   to choose which methods need interfaces. Add each through the
   [`library-interface` skill](../.agents/skills/library-interface/SKILL.md).

## Intended regression

A committed small crate under `examples/`, written as ordinary Rust rather
than shaped for the verifier, that parses and summarizes text: for example a
word or token counter over a `&str` that returns a `Vec` of `(String, usize)`
pairs, with a generic helper bounded by `Ord`. Its sidecar proves panic
freedom and one functional property per public function. The test locks it,
verifies it offline with the front end removed, and checks refusals for a
byte-index split that is not on a char boundary and for a call to a `str`
method that has no interface.

## Violated invariant

An ordinary small safe-Rust crate that handles text and uses standard trait
bounds imports and verifies; its standard-library calls are seen only through
Click interfaces.

## Acceptance criteria

- `library/rust/` has `str` and `String` interfaces with the operations in
  requirement 1. The coverage matrix's "Strings" row lists the supported
  operations and remaining limits.
- Generic code bounded by `PartialEq`, `Eq`, `PartialOrd`, `Ord` or `Clone`
  verifies for every type, with a refusal test for a bound outside the list.
- The regression crate and its refusals pass in the gate.
- The Rust reference and coverage matrix describe strings, the trait bounds,
  and the added standard-library methods, each with a checked example.
