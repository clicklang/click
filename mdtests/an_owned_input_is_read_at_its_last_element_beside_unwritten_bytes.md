# The last element of an owned input is apart too

```c filename=t.c
int f(int *p, int *z, int i, int n) {
    int r = z[n - 1];
    return r;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* z, int32 i, int32 n) {
    owns uninitialized(p[0..4]);
    owns z[0..n];
    requires 1 <= n;
    ensures result == result;
}
```

```expect
pass
```
