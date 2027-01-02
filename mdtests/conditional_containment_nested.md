# An unknown inner count does not force the outer one to zero

```c filename=bag.c
void f(int *x, int n, int m) {}
```

```click
verifying "bag.c";
resource inner(x: int32*) { owns *x; }
resource cell(x: int32*, m: int32) { owns m of inner(x); }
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
