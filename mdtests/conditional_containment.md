# Containment follows the count of a folded child

A positive count makes the cell part of the bag. Holding the integer
separately rules that out. The proofs leave the resources folded.

```c filename=bag.c
void conditional(int *x, int n) {}
void separate_cell(int *x, int n) {}
void stated(int *x, int n) {}
```

```click
verifying "bag.c";

resource cell(x: int32*) { owns *x; }
resource bag(x: int32*, n: int32) { owns n of cell(x); }

void conditional(int32* x, int32 n) {
    owns bag(x, n);
    ensures 0 < n implies contains(bag(x, n), cell(x));
} by {
    have 0 < n implies contains(bag(x, n), cell(x)) by close();
    step_until(function.exit);
    close();
}

void separate_cell(int32* x, int32 n) {
    owns bag(x, n);
    owns *x;
    ensures n == 0;
} by {
    have separate(bag(x, n), memory(*x)) by close();
    have n == 0 by close();
    step_until(function.exit);
    close();
}

void stated(int32* x, int32 n) {
    owns bag(x, n);
    requires separate(bag(x, n), memory(*x));
    ensures n == 0;
}
```

```expect
pass
```
