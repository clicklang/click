# Separation from one required element excludes a pair

```c filename=view.c
void view(int *x, int n) {}
```

```click
verifying "view.c";
resource cell(x: int32*) { owns x[0..2]; }
resource bag(x: int32*, n: int32) { owns n of cell(x); }

void view(int32* x, int32 n) {
    owns bag(x, n);
    requires separate(bag(x, n), memory(x[1]));
    ensures n == 0;
} by {
    have n == 0 by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
