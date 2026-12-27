# A bounded index of an input is apart from the output buffer

```c filename=t.c
int f(int *w, const unsigned char *in, unsigned char **out, int i) {
    *w = 1;
    int r = in[i];
    return r;
}
```

```click
verifying "t.c";

int32 f(int32* w, const uint8* in, uint8** out, int32 i) {
    requires 0 <= i and i < 8;
    owns w[0..1];
    views in[0..8];
    owns out[0..1];
    owns uninitialized(out[0][0..4]);
    ensures result == (in[i] as int32);
}
```

```expect
pass
```
