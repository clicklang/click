# An `uninitialized(...)` guarded clause is not held as the written one

`u` and `w` have one body, except that `u` says its elements may be unwritten.
Holding the clause of `u` does not give the clause of `w`.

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
    consumes u(d, o, c);
    produces w(d, o, c);
} by {
    unfold(u(d, o, c));
    step_until(function.exit);
    fold(w(d, o, c));
    close();
}
```

```expect
fail: missing resource fact
```
