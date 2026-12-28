# One local does not back a view of a pair

A local's bytes need no owner to be lent, but the two pieces of `pair(&x, &x)`
are still to be separate, and here they are one local.

```c filename=one_local_does_not_back_a_view_of_a_pair.c
void two(int *s, int *r) { }
int run(void) { int x; x = 1; two(&x, &x); return x; }
```

```click
import click::separation;

verifying "one_local_does_not_back_a_view_of_a_pair.c";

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

int32 run() {
    ensures result == 5;
} by {
    step();
    step();
    step();
    apply(differ(&x, &x));
    step_until(function.exit);
    close();
}
```

```expect
fail: cannot supply
```
