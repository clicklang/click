# A positive premise is required to use conditional containment

```c filename=bag.c
void f(int *x, int n) {}
```

```click
verifying "bag.c";
resource cell(x: int32*) { owns *x; }
resource bag(x: int32*, n: int32) { owns n of cell(x); }

void f(int32* x, int32 n) {
    owns bag(x, n);
    ensures contains(bag(x, n), cell(x));
} by {
    have 0 < n implies contains(bag(x, n), cell(x)) by close();
    have contains(bag(x, n), cell(x)) by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `contains(bag(x, n), cell(x))`
```
