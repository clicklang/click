# An outer case keeps memory after an undecided case at function exit

The inner `if` is about nothing the function owns. After it, the outer arm still
knows `p == q` and owns `*q`, so `fold(cell(p))` has its cell.

```c filename=an_outer_case_keeps_memory_after_an_undecided_case_at_function_exit.c
int f(int *p, int *q, int *o, int n) {
    *o = 1;
    return 0;
}
```

```click
verifying "an_outer_case_keeps_memory_after_an_undecided_case_at_function_exit.c";

resource cell(o: int32*) { owns *o; }

int32 f(int32* p, int32* q, int32* o, int32 n) {
    requires p == q;
    consumes *q;
    consumes *o;
    produces cell(o);
    produces cell(p);
} by {
    if n == 7 {
        step_until(function.exit);
        fold(cell(o));
        if o == p { } else { }
        fold(cell(p));
    } else {
        step_until(function.exit);
        fold(cell(o));
        fold(cell(p));
    }
}
```

```expect
pass
```
