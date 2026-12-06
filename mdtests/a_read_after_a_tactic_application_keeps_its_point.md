# A read after a tactic application keeps the point the application stood at

A tactic application runs no C statement. `noop()` stages no step, so the
proof state after it stands at the program point it stood at before,
`statement(1).entry`, after the first store. The `have` after it reads `*p` at
that point, and `at(statement(1).entry, *p)` after the next step names the
same point. Point identity is not visible in Surface syntax (a read is
named through its memory version), so this file passes whether or not the
application mints a point; the kernel tests in
`src/kernel/functions/tactic_point_tests.rs` check the point itself.

```c filename=read_after_tactic.c
void f(int *p) {
    *p = 1;
    *p = 2;
}
```

```click
verifying "read_after_tactic.c";

tactic noop() {
    ensures 1 == 1;
} by {
    have 1 == 1 by close();
}

void f(int32* p) {
    owns *p;
    ensures *p == 2;
} by {
    step();
    noop();
    have *p == 1 by close();
    step();
    have at(statement(1).entry, *p) == 1 by close();
}
```

```expect
pass
```
