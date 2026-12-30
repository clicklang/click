# an argument of a call that returns a block may overflow

`a[j] + 1` may overflow. The refusal names that sum alone, not the bounds of the
block that `fresh` returns, which exist only after the call.

```c filename=t.c
int *fresh(int v);
int h(int *a, int j) {
    int *p = fresh(a[j] + 1);
    return 0;
}
```

```click
verifying "t.c";

extern int32* fresh(int32 v) {
    produces allocation(result, 4);
}

int32 h(int32* a, int32 j) {
    views a[0..4];
    requires 0 <= j and j < 4;
    ensures result == 0;
}
```

```expect
fail: `(to_integer((a[j] as int32)) + 1) <= 2147483647 and (to_integer((a[j] as int32)) + 1) >= -2147483648`
```
