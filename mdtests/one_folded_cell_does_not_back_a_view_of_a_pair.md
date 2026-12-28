# One folded cell does not back a view of a pair

The caller holds its one cell folded in `cell(d)`. Its body covers one piece of
`pair(d, d)`, not both.

```c filename=one_folded_cell_does_not_back_a_view_of_a_pair.c
void two(int *s, int *r) { }
int run(int *d) { two(d, d); return 1; }
```

```click
import click::separation;

verifying "one_folded_cell_does_not_back_a_view_of_a_pair.c";

resource cell(p: int32*) { owns *p; }

resource pair(p: int32*, q: int32*) { owns *p; owns *q; }

theorem differ(a: int32*, b: int32*) {
    requires separate(memory(*a), memory(*b));
    ensures a != b;
}

void two(int32* s, int32* r) {
    views pair(s, r);
    ensures separate(memory(*s), memory(*r));
} by {
    observe(pair(s, r));
    step_until(function.exit);
    close();
}

int32 run(int32* d) {
    owns cell(d);
    ensures result == 5;
} by {
    step();
    apply(differ(d, d));
    step_until(function.exit);
    close();
}
```

```expect
fail: cannot supply `views pair(d, d)` at this call
```
