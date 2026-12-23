# A quantifier that reuses a parameter's name reads the current state

The bound `a` is any pointer equal to `b`, read as it is now.

```c filename=p.c
void f(int *p) { p[0] = 2; }
```

```click
verifying "p.c";

predicate every_alias(b: int32*, a: int32*) {
    forall (a: int32*) { a == b implies a[0] == 2 }
}

void f(int32* p) {
    owns p[0..1];
    requires p[0] == 1;
    ensures every_alias(p, old(p));
} by {
    step();
    step();
    have every_alias(p, old(p)) by {
        reveal(every_alias(p, old(p)));
        have forall (z: int32*) { z == p implies z[0] == 2 } by {
            intro() { intro() { rewrite(z, p); close(); } }
        }
        close();
    }
    close();
}
```

```expect
pass
```
