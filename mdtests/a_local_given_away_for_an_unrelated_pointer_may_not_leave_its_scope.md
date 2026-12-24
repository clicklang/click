# A local given away for an unrelated pointer may not leave its scope

Nothing says that the storage the call returns is `x`, so whatever took `x`
may still own it when the arm ends.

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
}

int32 f(int32 n) {
    ensures result == 7;
}
```

```expect
fail: the lifetime of local `x` ends while its complete storage is not owned here
```
