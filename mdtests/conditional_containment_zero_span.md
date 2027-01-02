# Separation from an empty range permits a positive quantity

```c filename=bag.c
void f(int *x, int n, int m) {}
```

```click
verifying "bag.c";
resource cell(x: int32*, m: int32) { owns x[0..m]; }
resource bag(x: int32*, n: int32, m: int32) { owns n of cell(x, m); }

void f(int32* x, int32 n, int32 m) {
    owns bag(x, n, m);
    requires m == 0;
    requires separate(bag(x, n, m), memory(x[0..m]));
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
