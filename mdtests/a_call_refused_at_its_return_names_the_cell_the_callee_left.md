# A call refused at its return names the cell the callee left

`resize` returns `cells(n, d)`, whose length is the `*n` it leaves behind. It
promises nothing about that value, so the returned range may reach the two
cells `f` kept, and the call is refused.

The pending goal reads `*n` after the call's effect. That point is named
`statement(0).effect`, as it is once the call is accepted, although the refused
call never records it. The goal holds only by what `resize` ensures: with
`ensures *n == 0;` the call verifies, and the
`a_refused_returns_goal_states_the_same_fact_after_the_accepted_call` test
states the same goal after it.

```c filename=resize.c
void resize(int *n, int *d);

int f(int *n, int *d) {
    resize(n, d);
    return 0;
}
```

```click
resource cells(n: int32*, d: int32*) {
    owns *n;
    owns d[0..*n];
    fact 0 <= *n;
}

verifying "resize.c";

extern void resize(int32 *n, int32 *d) {
    owns cells(n, d);
}

int32 f(int32 *n, int32 *d) {
    consumes *n;
    consumes d[0..2];
    requires *n == 0;
    ensures result == 0;
} by {
    fold(cells(n, d));
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: pending goal: separate(memory((d as (int32 *))[0..at(statement(0).effect, n[0])]), memory((d as (int32 *))[0..2]))
```
