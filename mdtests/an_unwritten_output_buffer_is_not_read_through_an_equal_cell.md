# A pointer loaded from an equal cell is the unwritten buffer

```c filename=t.c
int f(int *w, unsigned char **out, unsigned char **pp) {
    *w = 1;
    int r = pp[0][1];
    int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
```

```click
verifying "t.c";

int32 f(int32* w, uint8** out, uint8** pp) {
    requires pp == out;
    owns w[0..1];
    owns out[0..1];
    owns uninitialized(out[0][0..4]);
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
