`click verify a.click` accepts `last` returning its first argument. `last(None, Some(1))` returns `Some(1)`.

Assigning to a local whose type is an enum or library value updates the variable and not its
memory (`write_program_lvalue_paths_for_initialization`, `src/kernel/eval/statements.rs`).
A borrow after the assignment reads the old value.
