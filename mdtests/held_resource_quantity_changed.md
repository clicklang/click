# A quantity bound belongs to the value read before the store

Entry and opening justify the first read. The fold reads the new value
of `*n`, which could now be negative.

```c filename=quantity.c
void keep(int *p, int *n, int fresh) { *n = fresh; }
```

```click
verifying "quantity.c";
resource cell(p: int32*) { owns *p; }
resource bundle(p: int32*, n: int32*) {
    owns *n;
    owns *n of cell(p);
}
void keep(int32* p, int32* n, int32 fresh) {
    owns bundle(p, n);
} by {
    unfold(bundle(p, n));
    have 0 <= *n;
    step();
    fold(bundle(p, n));
    step_until(function.exit);
    close();
}
```

```expect
fail: could not lower `fold(bundle(
```
