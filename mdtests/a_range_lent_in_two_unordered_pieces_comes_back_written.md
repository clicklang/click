# a range lent in two unordered pieces comes back written

`touch` borrows both elements and may not leave either unwritten, so the whole
array is still written when it comes back, although nothing says which element
comes first.

```c filename=t.c
void touch(int *x, int *y);
void f(int *a, int i, int j, int n) { touch(a + i, a + j); }
```

```click
verifying "t.c";

import click::separation;

extern void touch(int32 *x, int32 *y) {
    owns uninitialized(x[0..1]);
    owns y[0..1];
}

void f(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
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
pass
```
