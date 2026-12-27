# One cell does not back a view of a pair

`pair(s, r)` owns two separate cells, and `two` proves that from its view. A
caller that holds one cell cannot lend `pair(d, d)`: each piece the body writes
needs a cell of its own. `run` returns 1.

```c filename=one_cell_does_not_back_a_view_of_a_pair.c
void two(int *s, int *r) { }
int run(int *d) { two(d, d); return 1; }
```

```click
import click::separation;

verifying "one_cell_does_not_back_a_view_of_a_pair.c";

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
    owns *d;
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
