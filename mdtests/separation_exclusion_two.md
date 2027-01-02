# Separate bags cannot both contain the same cell

```c filename=bag.c
void f(int *x, int n, int m) {}
```

```click
verifying "bag.c";
resource cell(x: int32*) { owns *x; }
resource bag(x: int32*, n: int32) { owns n of cell(x); }

void f(int32* x, int32 n, int32 m) {
    owns bag(x, n);
    owns bag(x, m);
    ensures n == 0 or m == 0;
} by {
    have not (0 < n and 0 < m) by close();
    have n == 0 or m == 0 by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
