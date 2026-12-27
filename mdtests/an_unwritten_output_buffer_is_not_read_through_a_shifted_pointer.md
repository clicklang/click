# An equality with an offset on both sides still names the buffer

```c filename=t.c
int f(int *w, unsigned char **out, unsigned char *z) {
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

int32 f(int32* w, uint8** out, uint8* z) {
    requires z + 2 == out[0] + 3;
    owns w[0..1];
    owns out[0..1];
    owns uninitialized(out[0][0..4]);
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
