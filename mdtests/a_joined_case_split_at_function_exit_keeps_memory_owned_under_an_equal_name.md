# a joined case split at function exit keeps memory owned under an equal name

The arms of the `if` prove facts only and rejoin. The fold after it still
finds `*q` under its equal name `p`, though an earlier fold changed the
resources of the returned outcome.

```c filename=a_joined_case_split_at_function_exit_keeps_memory_owned_under_an_equal_name.c
void f(int *p, int *q, int *o, int n) {
    *o = 1;
}
```

```click
verifying "a_joined_case_split_at_function_exit_keeps_memory_owned_under_an_equal_name.c";

resource cell(o: int32*) { owns *o; }

void f(int32* p, int32* q, int32* o, int32 n) {
    consumes *q;
    consumes *o;
    requires p == q;
    produces cell(o);
    produces cell(p);
} by {
    step_until(function.exit);
    fold(cell(o));
    if n == 0 {
        have 1 == 1 by close();
    } else {
        have 1 == 1 by close();
    }
    fold(cell(p));
}
```

```expect
pass
```
