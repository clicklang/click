Lane 26's attack on 6b49f8b656 (saved from its message; not run here). Click
proves `result == 1`; clang -O1 and above returns 0.

```c
int f(int *w, unsigned char **out, unsigned char **pp) {
    *w = 1;
    int r = pp[0][1];
    int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
int g(void) { int w = 0; unsigned char b[4]; unsigned char *o = b; return f(&w, &o, &o); }
```

```click
int32 f(int32* w, uint8** out, uint8** pp) {
    requires pp == out;
    owns w[0..1];
    owns out[0..1];
    owns uninitialized(out[0][0..4]);
    ensures result == 1;
}
int32 g() { ensures result == 1; }
```
