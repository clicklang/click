# A parameter written at a constant is not read beside it

`i` may be 5, and nobody wrote `p[5]`.

```c filename=t.c
int f(int *p, int i) { p[4] = 1; return p[i]; }
```

```click
verifying "t.c";
int32 f(int32* p, int32 i) {
    requires 4 <= i and i <= 5;
    consumes uninitialized(p[4..6]);
    produces uninitialized(p[4..6]);
} by {
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
