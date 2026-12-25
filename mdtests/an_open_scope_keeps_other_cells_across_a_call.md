# An open scope keeps other cells across a call

The control. `set` is given `p[0]` only, so the exposed `p[1]` and the folded
`cell(q)` keep their values, and the scope closes once `p[0]` is restored.

```c filename=an_open_scope_keeps_other_cells_across_a_call.c
void set(int *p) {
    *p = 7;
}

int f(int *p, int *q) {
    set(p);
    p[0] = 0;
    return p[1] + *q;
}
```

```click
verifying "an_open_scope_keeps_other_cells_across_a_call.c";

resource cell(p: int32*) {
    owns *p;
    fact *p == 0;
}

resource pair(p: int32*) {
    owns p[0..2];
    fact p[0] == 0;
    fact p[1] == 0;
}

void set(int32* p) {
    owns *p;
    ensures *p == 7;
}

int32 f(int32* p, int32* q) {
    owns pair(p);
    owns cell(q);
    ensures result == 0;
} by {
    with(pair(p)) {
        step();
        step();
        with(cell(q)) {
            step();
        }
    }
    close();
}
```

```expect
pass
```
