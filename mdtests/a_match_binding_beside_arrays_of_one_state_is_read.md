# A match binding beside arrays of one state is read there

Both arrays are read now, so the pointer in the `Box` is too.

```c filename=p.c
void f(int *p) { p[0] = 2; }
```

```click
verifying "p.c";

spec enum Box { Empty, Full(int32*) }

predicate q(a: int32*, b: int32*) {
    (match Box::Full(b) { Box::Empty => 2, Box::Full(c) => c[0] }) == 2
}

theorem u(a: int32*, b: int32*) {
    requires q(a, b);
    ensures b[0] == 2 by { reveal(q(a, b)); close(); }
}

void f(int32* p) {
    owns p[0..1];
    requires p[0] == 1;
    ensures p[0] == 2;
} by {
    step();
    step();
    have q(p, p) by { reveal(q(p, p)); close(); }
    apply(u(p, p));
    have p[0] == 2 by { close(); }
    close();
}
```

```expect
pass
```
