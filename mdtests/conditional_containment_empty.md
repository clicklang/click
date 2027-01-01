# An optional cell can be absent even when the count is positive

```c filename=bag.c
void f(int *x, int n, int m) {}
```

```click
verifying "bag.c";
resource cell(x: int32*, m: int32) { if m == 1 { owns *x; } }
resource bag(x: int32*, n: int32, m: int32) { owns n of cell(x, m); }

void f(int32* x, int32 n, int32 m) {
    owns bag(x, n, m);
    owns *x;
    ensures n == 0;
} by {
    have n == 0 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `n == 0`
```
