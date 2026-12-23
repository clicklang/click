# Two `let` names that swap a predicate's parameters keep their states

Both names are `b`, the array as it is now, whichever parameter they are named after.

```c filename=p.c
void f(int *p) { p[0] = 2; }
```

```click
verifying "p.c";

predicate q(a: int32*, b: int32*) {
    let a = b;
    let b = a;
    a[0] == 2 and b[0] == 2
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
