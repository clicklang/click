# A match binding beside arrays of two states is refused

Nothing records which state the pointer in the `Box` belongs to, so the read
has none to stand at.

```c filename=p.c
void f(int *p) { p[0] = 2; }
```

```click
verifying "p.c";

spec enum Box { Empty, Full(int32*) }

predicate q(a: int32*, b: int32*) {
    (match Box::Full(b) { Box::Empty => 1, Box::Full(c) => c[0] }) == 1
}

theorem u(a: int32*, b: int32*) {
    requires q(a, b);
    ensures b[0] == 1 by { reveal(q(a, b)); close(); }
}

void f(int32* p) {
    owns p[0..1];
    requires p[0] == 1;
    ensures 0 == 1;
} by {
    step();
    step();
    have q(old(p), p) by { reveal(q(old(p), p)); close(); }
    apply(u(old(p), p));
    have p[0] == 1 by { close(); }
    close();
}
```

```expect
fail:the arrays here are given at different states, and `c` does not start from one array parameter
```
