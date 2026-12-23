# A conditional pointer reads in the state both its branches are in

Both branches are `b`, so `c` reads the array as it is now.

```c filename=p.c
void f(int *p) { p[0] = 2; }
```

```click
verifying "p.c";

predicate q(a: int32*, b: int32*) {
    let c: int32* = if a[0] == 1 { b } else { b };
    c[0] == 2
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
    have q(old(p), p) by { reveal(q(old(p), p)); close(); }
    apply(u(old(p), p));
    have p[0] == 2 by { close(); }
    close();
}
```

```expect
pass
```
