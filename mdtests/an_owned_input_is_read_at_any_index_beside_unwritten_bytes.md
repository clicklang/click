# An owned input is apart from another clause's unwritten bytes

```c filename=t.c
int f(int *p, int *z, int i, int n) {
    int r = z[i];
    return r;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32* z, int32 i, int32 n) {
    owns uninitialized(p[0..4]);
    owns z[0..n];
    requires 0 <= i and i < n;
    ensures result == result;
}
```

```expect
pass
```
