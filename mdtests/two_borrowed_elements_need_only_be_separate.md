# two borrowed elements need only be separate

A call that borrows `a[i]` and `a[j]` needs both elements to be inside the
caller's array and separate from each other. It does not need to know which
comes first. The caller proves the separation like any other fact, here from
`i != j`, and holds the whole array again afterwards.

```c filename=two_borrowed_elements_need_only_be_separate.c
void swap(int *x, int *y) {
    int t = *x;
    *x = *y;
    *y = t;
}

void clear3(int *x, int *y, int *z) { *x = 0; *y = 0; *z = 0; }

void unordered(int *a, int i, int j, int n) {
    swap(a + i, a + j);
}

void descending(int *a, int i, int j, int n) {
    swap(a + i, a + j);
    swap(a + j, a + i);
    a[j] = 1;
}

void wide(int *a, unsigned long i, unsigned long j, unsigned long n) {
    swap(&a[i], &a[j]);
}

void three(int *a, int i, int j, int k, int n) {
    clear3(a + i, a + j, a + k);
}
```

```click
verifying "two_borrowed_elements_need_only_be_separate.c";

import click::separation;

void swap(int32 *x, int32 *y) {
    owns x[0..1];
    owns y[0..1];
    ensures *x == old(*y);
    ensures *y == old(*x);
}

void clear3(int32 *x, int32 *y, int32 *z) {
    owns x[0..1];
    owns y[0..1];
    owns z[0..1];
}

void unordered(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    requires i != j;
    owns a[0..n];
    ensures a[i] == old(a[j]);
    ensures a[j] == old(a[i]);
} by {
    have separate(memory(a[i]), memory(a[j])) by {
        apply(separation::separate_elements(a, i, j));
    }
    step_until(function.exit);
}

void descending(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= j;
    requires j < i;
    requires i < n;
    owns a[0..n];
    ensures a[j] == 1;
} by {
    have separate(memory(a[i]), memory(a[j])) by {
        apply(separation::separate_elements(a, i, j));
    }
    step_until(function.exit);
}

void wide(int32 *a, uint64 i, uint64 j, uint64 n) {
    requires i < n;
    requires j < n;
    requires n < 1000;
    requires i != j;
    owns a[0..n];
} by {
    have separate(memory(a[i]), memory(a[j])) by {
        apply(separation::separate_elements(a, i, j));
    }
    step_until(function.exit);
}

void three(int32 *a, int32 i, int32 j, int32 k, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    requires 0 <= k;
    requires k < n;
    requires i != j;
    requires i != k;
    requires j != k;
    owns a[0..n];
} by {
    have separate(memory(a[i]), memory(a[j])) by {
        apply(separation::separate_elements(a, i, j));
    }
    have separate(memory(a[i]), memory(a[k])) by {
        apply(separation::separate_elements(a, i, k));
    }
    have separate(memory(a[j]), memory(a[k])) by {
        apply(separation::separate_elements(a, j, k));
    }
    step_until(function.exit);
}
```

```expect
pass
```
