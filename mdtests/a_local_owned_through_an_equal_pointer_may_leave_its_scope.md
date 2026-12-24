# A local owned through an equal pointer may leave its scope

The call returns ownership of `x` under the name `a`. Since `a == &x`, the
function still owns the whole local when the arm ends.

```c filename=main.c
extern int* same(int* p);

int f(int n) {
    int r = 7;
    if (n) {
        int x = 1;
        int* a = same(&x);
        a[0] = 7;
        r = 7;
    }
    return r;
}
```

```click
verifying "main.c";

extern int32* same(int32* p) {
    consumes p[0..1];
    produces result[0..1];
    ensures result == p;
}

int32 f(int32 n) {
    ensures result == 7;
}
```

```expect
pass
```
