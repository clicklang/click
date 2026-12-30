# A written guarded clause serves as an `uninitialized(...)` one

Written elements may always be held with no claim about them.

```c filename=t.c
void f(int *d, int *o, int c) { }
```

```click
verifying "t.c";

resource u(d: int32*, o: int32*, c: int32) {
    owns o[0..c];
    forall (k: int32) where 0 <= k and k < c {
        if o[k] == 0 {
            owns uninitialized(d[k..k + 1]);
        }
    }
}

resource w(d: int32*, o: int32*, c: int32) {
    owns o[0..c];
    forall (k: int32) where 0 <= k and k < c {
        if o[k] == 0 {
            owns d[k..k + 1];
        }
    }
}

void f(int32* d, int32* o, int32 c) {
    consumes w(d, o, c);
    produces u(d, o, c);
} by {
    unfold(w(d, o, c));
    step_until(function.exit);
    fold(u(d, o, c));
    close();
}
```

```expect
pass
```
