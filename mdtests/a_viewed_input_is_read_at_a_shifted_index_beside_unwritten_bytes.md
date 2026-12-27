# A shifted index of a viewed input is apart too

```c filename=t.c
int f(int *p, int *z, int i, int n) {
    int r = z[i - 1];
    return r;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* z, int32 i, int32 n) {
    owns uninitialized(p[0..4]);
    views z[0..4];
    requires 1 <= i and i <= 4;
    ensures result == result;
}
```

```expect
pass
```
