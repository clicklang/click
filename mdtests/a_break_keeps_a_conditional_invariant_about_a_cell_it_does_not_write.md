# A `break` keeps a conditional invariant about a cell it does not write

The invariants read `*p` under an implication and in a disjunction. The `break`
writes `*q`, so `*p` keeps its value and both still hold after the loop.

```c filename=a_break_keeps_a_conditional_invariant_about_a_cell_it_does_not_write.c
void f(int *p, int *q, int c, int n) {
    while (n) {
        *q = 1;
        break;
    }
}
```

```click
verifying "a_break_keeps_a_conditional_invariant_about_a_cell_it_does_not_write.c";

void f(int32* p, int32* q, int32 c, int32 n) {
    requires c == 0 implies *p == 3;
    requires *p == 3 or *p == 7;
    owns *p;
    owns *q;
    ensures c == 0 implies *p == 3;
    ensures *p == 3 or *p == 7;
} by {
    loop {
        decreases 1;
        invariant c == 0 implies *p == 3;
        invariant *p == 3 or *p == 7;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
