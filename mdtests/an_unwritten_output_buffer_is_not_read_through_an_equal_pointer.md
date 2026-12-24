# An unwritten output buffer is not read through an equal pointer

`z` is another name for the unwritten bytes behind `out[0]`, so reading it
reads bytes nothing wrote.

```c filename=read.c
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
verifying "read.c";
int32 f(int32* w, uint8** out, uint8* z) {
    requires z == out[0] + 1;
    owns w[0..1];
    owns out[0..1];
    owns uninitialized(out[0][0..4]);
    ensures result == 1;
}
```

```expect
fail: undefined behavior: read of uninitialized storage
```
