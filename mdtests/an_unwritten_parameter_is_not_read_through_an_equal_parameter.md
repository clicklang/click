# An equal parameter names the same unwritten bytes

```c filename=t.c
int f(int *w, unsigned char *p, unsigned char *z) {
    *w = 1;
    int r = z[1];
    int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
```

```click
verifying "t.c";

int32 f(int32* w, uint8* p, uint8* z) {
    requires z == p;
    owns w[0..1];
    owns uninitialized(p[0..4]);
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
