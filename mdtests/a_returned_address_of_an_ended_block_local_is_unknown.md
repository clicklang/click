# A returned address of a local whose block has ended is unknown

`x` ends with its block, before the `return`. GCC at `-O2` returns null here,
as it does for `return &x;`.

```c filename=t.c
int *g(int n) {
    int *p;
    {
        int x = 1;
        p = &x;
    }
    return p;
}
```

```click
verifying "t.c";

int32* g(int32 n) { ensures result != 0; }
```

```expect
fail: `ensures result != 0` failed
```
