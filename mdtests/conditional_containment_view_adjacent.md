# A view of an adjacent cell does not force the quantity to zero

```c filename=bag.c
void f(int *x, int n) {}
```

```click
verifying "bag.c";
resource cell(x: int32*) { owns *x; }
resource bag(x: int32*, n: int32) { owns n of cell(x); }

void f(int32* x, int32 n) {
    owns bag(x, n);
    views x[1];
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
