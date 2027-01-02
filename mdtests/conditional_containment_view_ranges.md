# Declared views survive pointer equality and range normalization

```c filename=ranges.c
void alias(int *x, int *y, int n) {}
void adjacent(int *x, int n) {}
```

```click
verifying "ranges.c";
resource cell(x: int32*) { owns *x; }
resource bag(x: int32*, n: int32) { owns n of cell(x); }

void alias(int32* x, int32* y, int32 n) {
    requires y == x;
    owns bag(x, n);
    views *y;
    ensures n == 0;
}

void adjacent(int32* x, int32 n) {
    owns bag(x, n);
    views *x;
    views x[1];
    ensures n == 0;
}
```

```expect
pass
```
