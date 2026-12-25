# A quantified pointer beside arrays of one state is read there

Both arrays are read now, so the bound `a` is too, whatever its name.

```c filename=p.c
void f(int *p) { p[0] = 2; }
```

```click
verifying "p.c";

predicate every_alias(a: int32*, b: int32*) {
    forall (a: int32*) { a == b implies a[0] == 2 }
}

theorem u(a: int32*, b: int32*) {
    requires every_alias(a, b);
    ensures b[0] == 2 by {
        reveal(every_alias(a, b));
        instantiate(forall (r: int32*) { r == b implies r[0] == 2 }, b);
        close();
    }
}

void f(int32* p) {
    owns p[0..1];
    requires p[0] == 1;
    ensures p[0] == 2;
} by {
    step();
    step();
    have every_alias(p, p) by {
        reveal(every_alias(p, p));
        have forall (z: int32*) { z == p implies z[0] == 2 } by {
            intro() { intro() { rewrite(z, p); close(); } }
        }
        close();
    }
    apply(u(p, p));
    have p[0] == 2 by { close(); }
    close();
}
```

```expect
pass
```
