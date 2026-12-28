# a case split at function exit keeps memory owned under an equal name

The fold before the `if` changes the resources of the returned outcome. The
contract rules out `n == 0`, so the other arm continues alone. It starts from
that change and finds `*q` under its equal name `p`.

```c filename=a_case_split_at_function_exit_keeps_memory_owned_under_an_equal_name.c
void f(int *p, int *q, int *o, int n) {
    *o = 1;
}
```

```click
verifying "a_case_split_at_function_exit_keeps_memory_owned_under_an_equal_name.c";

resource cell(o: int32*) { owns *o; }

void f(int32* p, int32* q, int32* o, int32 n) {
    consumes *q;
    consumes *o;
    requires p == q;
    requires n == 5;
    produces cell(o);
    produces cell(p);
} by {
    step_until(function.exit);
    fold(cell(o));
    if n == 0 {
        fold(cell(p));
    } else {
        fold(cell(p));
    }
}
```

```expect
pass
```
