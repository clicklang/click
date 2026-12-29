# two separate elements must both be owned

Separation does not put `a[j]` inside the array. `j` may be `n`, so the caller
does not hold it.

```c filename=two_separate_elements_must_both_be_owned.c
void both(int *x, int *y);

void caller(int *a, int i, int j, int n) {
    both(a + i, a + j);
}
```

```click
verifying "two_separate_elements_must_both_be_owned.c";

import click::separation;

extern void both(int32 *x, int32 *y) {
    owns x[0..1];
    owns y[0..1];
}

void caller(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j <= n;
    requires i != j;
    owns a[0..n];
} by {
    have separate(memory(a[i]), memory(a[j])) by {
        apply(separation::separate_elements(a, i, j));
    }
    step_until(function.exit);
}
```

```expect
fail: held `owns a[0..n]` covers `a[j]` only when `0 <= j` and `(j + 1) <= n`
```
