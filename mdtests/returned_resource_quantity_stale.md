# An old value cannot survive transfer

The helper receives exactly one unit, so it can change `*p`. The caller
recovers the cell without its previous value.

```c filename=transfer.c
void write(int *p, int n) { *p = 42; }
int caller(int *p) {
    *p = 7;
    write(p, 1);
    return *p;
}
```

```click
verifying "transfer.c";
resource cell(p: int32*) { owns *p; }
resource bundle(p: int32*, n: int32) { owns n of cell(p); }

void write(int32* p, int32 n) {
    requires n == 1;
    owns bundle(p, n);
} by {
    unfold(bundle(p, n));
    unfold(cell(p));
    step();
    fold(cell(p));
    fold(bundle(p, n));
    step();
    close();
}

int32 caller(int32* p) {
    owns *p;
    ensures result == 7;
} by {
    step();
    fold(cell(p));
    fold(bundle(p, 1));
    step();
    unfold(bundle(p, 1));
    unfold(cell(p));
    step();
    close();
}
```

```expect
fail: `ensures result == 7` failed
```
