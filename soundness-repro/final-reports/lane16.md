# Lane 16 final report (18:40 UTC): borrows and views

Merged: 33 (#7601), 157 (#7624), 182 parts 1-3 and 192 (#7655), 205 (#7677), 251 (#7730).
Open: 83, #7760 at dd9c3441, CI green, 64 lines added, 97 removed, approved by the user, auto-merge refused by its permission check.
**#7760 and #7754 merge cleanly but do NOT compile together.** Fix built: keep `owner_supplying_view` and its scaling test, change
one expected message in `a_fold_may_not_view_a_cell_its_body_owns`. Whichever merges second needs it.
Waiting for the user, in lane 16's container and sent to the user as patches, both apply on dd9c3441:
- 56/114 "end locals safely": 302 added, 70 removed, two documented rules; open question: raise `RESOURCE_SEMANTICS_VERSION`?
- 182 part 4 (a counted resource may not return a borrow): 22 added, 16 removed.
Defects accepting nothing false: internal errors for `with(top(p))` around a call keeping `*p` with `p[0]` as a nested
argument; `with(...) { loop { ... } }`; a function viewing both `slot(z, y)` and `*y`; "loop control has no enclosing loop" for a
true `while` with `break`/`continue` under an `if` (254); `rewriting_a_pointer_cell_address_names_the_complete_read` takes 20-28 s of 30.
Random tests (about 7,600 programs): nothing false on the fixed builds.
Not verified: clippy, most nightly fixtures, C++ and Rust imports beyond CI; not modeled: condition variables, detached threads, Rust `Mutex`/`Arc`.
