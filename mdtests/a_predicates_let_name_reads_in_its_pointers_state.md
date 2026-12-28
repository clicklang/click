# A `let` name in a predicate reads in the state of its pointer

`c` is `b`, the array as it is now, although the predicate's first array is the
entry one. A read of `c` at the entry would state the old value of `p[0]`.

```c filename=p.c
void f(int *p) { p[0] = 2; }
```

```click
verifying "p.c";

predicate q(a: int32*, b: int32*) { let c = b; c[0] == 1 }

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
fail:could not establish `q(old(p), p)`
```
