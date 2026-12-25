ROW 339 (local b1fdb9c5c7) = lane 9's pushed 118cdbbc2f + master 7cd2653e01 + patch A.
- Size: 52 added, 11 removed in the verifier; 7 new mdtests, 1 new Rust test.
- Correct programs lost: none found. The gate, cJSON, 8 json-c proofs and 274 example files give the same results as before.
- Checked-in proofs or tests changed: none, only new ones.
- Still owed: (1) the gate on this exact commit. It passed on master and merged with #7938's 6908dc0935, but before the Rust test and C++ mdtest were added; both of those pass by themselves. (2) Linux rbtree. (3) One attack by lane 10 or 27.

PR title: "Read layout sizes of 2 GiB or more as positive"
PR body:
"`sizeof` in a contract, and the stride of an array row, were `int32` literals. At 2 GiB or more they read as negative, so Click proved `sizeof(struct b) < 0` in C, C++ and Rust, and that a function returning `sizeof(struct b)` does not return it. A size of 2 GiB or more is now a `uint64` and a stride of 2^31 or more an `int64`. Smaller ones keep their `int32` form, so existing proofs don't change. A value clause over a range past 4 GiB, whose byte count would wrap, is refused.

Seven new mdtests and one Rust import test. The nightly suite was not run."

ROW 357 (local WIP on master, patch B): prototype only.
Design check
- Part: C lowering (fast).
- Why this part: the C front end inserts the `int64` cast of a struct index itself, and it is the only place that can tell that cast from one the program wrote.
- Fast: no new search or scan; it reuses the kernel's range-checked cast.
- Fact-stable: the term stays the same; the cast only adds the duty `i <= INT64_MAX`, for unsigned 64-bit indexes.
- Failure: "missing prerequisite (int64 narrowing upper bound)" for an index in a variable. A constant index gives a poor message ("requires exactly one statement successor"), which the real version should improve.
Correct programs lost: 0 in the 7,425 mdtests, the example projects, and 423 shift programs with unsigned long indexes. Two refusal tests change their message: `a_field_at_an_unbounded_index_of_a_size_t_struct_array_block_is_refused` and `..._struct_range_is_refused`. Owed: cJSON, json-c, rbtree, and a proper marker in place of the prototype's borrowed `pointee_constant` flag. C only: C++ refuses the plain-array form, and its front end rejected my struct forms; Rust not tried.

MISLEADING MESSAGE (constant step left out): about 15 lines, by my estimate, in `memory_access_element_bound` (src/kernel/api.rs) and its caller. I haven't checked how many tests quote it.

PATCH A, on top of lane 9's branch:
(1) New mdtests/a_function_returning_a_size_of_two_gibibytes_returns_sizeof_rejected.md: title "A returned size of 2 GiB or more is not different from `sizeof`"; C `struct b { int x; int z[600000000]; int w; }; unsigned long f(void) { return sizeof(struct b); }`; contract `uint64 f() { ensures result != sizeof(struct b); }`; expect `fail: unclosed goal`.
(2) mdtests/an_element_of_an_array_row_of_two_gibibytes.md: retitle "An element of a row of 2 GiB or more has its own address"; keep `struct s`; replace f and g by `int f(struct s *n, long i) { return 0; }` and `int32 f(struct s* n, int64 i) { requires i == 1; ensures &n->a[0][5] == &n->a[0][5]; ensures address(&n->a[i][0]) == address(&n->a[0][0]) + 2200000000; }`.
(3) New mdtests/cpp_sizeof_a_class_of_two_gibibytes_agrees_with_cpp.md: fence `cpp filename=a.cpp function=f profile=normal_only`; `struct B { int x; unsigned char z[1100000000]; unsigned char y[1100000000]; int w; }; unsigned long f(B* b) noexcept { return sizeof(B); }`; contract `unsigned long f(B* b) { ensures result == sizeof(B); ensures sizeof(B) == 2200000008u64; }`; expect pass.
(4) tests/rust_import.rs, new test `a_struct_of_two_gibibytes_has_its_own_size`: Project::new with `#[repr(C)] pub struct B { pub x: i32, pub y: [u8; 1100000000], pub z: [u8; 1100000000], pub w: i32 }` and `pub fn f(b: &B) -> i32 { 1 }`, crate root `borrow::f`; `theorem size() { ensures sizeof(borrow::B) == 2200000008u64; }` must verify, and `sizeof(borrow::B) < 0` must fail with "`2200000008u64 < 0`".

PATCH B, in src/languages/c/syntax.rs: in `widened_stride`, set `pointee_constant: true` on the inserted cast; in the `Cast` lowering, just before `c_source_integer_conversion(lowered)`, add `if *pointee_constant && matches!(interface_type, InterfaceType::Int64(_)) { return lowered; }`.
