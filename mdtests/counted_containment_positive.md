# A positive count establishes containment

The first proof knows that a unit is present on entry. The second learns
it in a branch and can project the child by observing the bag there.

```c filename=positive.c
void known(int *x, int n) {}
void later(int *x, int n) {
    if (n > 0) { return; }
}
```

```click
verifying "positive.c";
resource cell(x: int32*) { owns *x; }
resource bag(x: int32*, n: int32) { owns n of cell(x); }

void known(int32* x, int32 n) {
    requires 0 < n;
    owns bag(x, n);
    ensures contains(bag(x, n), cell(x));
} by {
    have contains(bag(x, n), cell(x)) by close();
    step_until(function.exit);
    close();
}

void later(int32* x, int32 n) {
    owns bag(x, n);
} by {
    if (n > 0) {
        observe(bag(x, n));
        have contains(bag(x, n), cell(x)) by close();
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
