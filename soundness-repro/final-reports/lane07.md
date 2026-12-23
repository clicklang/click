# Lane 7 final report (18:14 UTC): equality and rewriting

Fixed and merged: 120, 84, a wrapped literal (#7594, #7625, #7659). Open: 262 (#7750, CI green),
281 (step part local, 12 lines), 209 (local on claude/soundness-07-incremental-strides, pushing was
denied: needs the user), 35 (prototype; needs a law the kernel proves at each use and `sizeof(T)` in
theorem statements), 127, 18, 166.

Panics, accepting nothing false: kernel/spec/result.rs:761, surface/diagnostics.rs:862,
kernel_term/offsets/written.rs:452 (debug), symbolic_layout.rs:146, resource_lowering.rs:714 (zero-sized
Rust types; before skipping them, check two zero-sized places aren't taken to differ), and casting an
arbitrary uint64 to a pointer in a theorem goal.
Internal errors shown to users: "a generated prerequisite has no Surface form", "a proof definedness
requirement does not round-trip", "the negation of an internal machine comparison goal with no Click
spelling", "Click did not classify this verifier failure", "Click could not express the requirement for
implicit proof search".
True claims refused: `q + 1u64 != q`; `p[j].field` with `j: uint32 < 2`; a `T*` theorem applied to a
match-bound pointer and its own datatype; with #7750, `views **a` over `&Box<T>` gets a misleading message.
Not verified: nightly for #7750; `standard_library_theorems_are_proved_by_their_own_entry_point` over 30 s there.
