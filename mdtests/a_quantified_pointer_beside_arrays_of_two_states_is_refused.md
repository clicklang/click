# A quantified pointer beside arrays of two states is refused

The bound `a` is any pointer equal to `b`, not the entry array the predicate's
parameter `a` is applied to. Read at the entry, it would carry the old value
of `p[0]` into the theorem's claim about the array as it is now.

```c filename=p.c
void f(int *p) { p[0] = 2; }
```

```click
verifying "p.c";

predicate every_alias(a: int32*, b: int32*) {
    forall (a: int32*) { a == b implies a[0] == 1 }
}

theorem u(a: int32*, b: int32*) {
    requires every_alias(a, b);
    ensures b[0] == 1 by {
        reveal(every_alias(a, b));
        instantiate(forall (r: int32*) { r == b implies r[0] == 1 }, b);
        close();
    }
}

void f(int32* p) {
    owns p[0..1];
    requires p[0] == 1;
    ensures 0 == 1;
} by {
    step();
    step();
    have every_alias(old(p), p) by {
        reveal(every_alias(old(p), p));
        have forall (z: int32*) { z == p implies at(function.entry, z[0]) == 1 } by {
            intro() { intro() { rewrite(z, p); close(); } }
        }
        close();
    }
    apply(u(old(p), p));
    have p[0] == 1 by { close(); }
    close();
}
```

```expect
fail:the arrays here are given at different states, and `a` does not start from one array parameter
```
