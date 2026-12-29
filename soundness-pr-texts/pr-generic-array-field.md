# Give a generic object one cell for each element of an array field

`click verify` stopped with a panic ("scalar cell read kind") on a class template that has an array field before a field of its type parameter, such as `template<class T> struct Box { int counts[2]; T value; };`, when a contract said `owns *this;` or `views *this;`.

When a contract holds a whole object, Click records a cell for each field at entry. For ordinary records an array field gets one cell per element. For generic records it got a single cell of array type, which nothing can read. Now both use the same function, `visit_typed_cells`.

This was a crash, not a wrong answer: no false claim was accepted.

Design check
- Part: contract lowering at function entry (fast)
- Why this part: it already creates these cells; this corrects their shape for generic records.
- Fast: the work is one cell per element of the arrays the held type declares, as for an ordinary record. Nothing else is read, and no scaling test was added.
- Slow: not applicable
- Fact-stable: no facts are read.
- Failure: unchanged

An array field after the type-parameter field is still refused, as before.

Test: mdtest `cpp_a_generic_object_owns_its_array_field.md`, which panics without the fix. On f77ae569a6, `scripts/check.sh` (11,478 tests), Clippy and the fact-stability audit pass, and so do 643 of 644 named nightly expansion, audit and diagnostic tests. The other one, `a_pointer_read_of_an_integer_cell_keeps_its_type_and_rewritten_domain`, fails the same way on that master without this change. The full nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
