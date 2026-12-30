# close proves two elements separate from their indices

A call that borrows two elements of one array needs them separate. Running the
call to the end of the function proves that from `i != j`, or from an order of
the two, and `close()` proves the same goal where it is written. Expansion
writes the index fact and the library law.

```c filename=solve_proves_elements_separate_from_their_indices.c
void swap(int *x, int *y) { int t = *x; *x = *y; *y = t; }
void copy(int *to, const int *from) { *to = *from; }

void unequal(int *a, int i, int j, int n) { swap(a + i, a + j); }
void ordered(int *a, int i, int j, int n) { copy(a + i, a + j); }
void wide(int *a, unsigned long i, unsigned long j, unsigned long n) { copy(&a[i], &a[j]); }
void with_first(int *a, int i, int n) { swap(a, a + i); }
void neighbours(int *a, int i, int n) { copy(&a[i], &a[i - 1]); }
void written(int *a, int i, int j, int n) { copy(a + i, a + j); }
```

```click
verifying "solve_proves_elements_separate_from_their_indices.c";

void swap(int32 *x, int32 *y) {
    owns x[0..1];
    owns y[0..1];
    ensures *x == old(*y);
    ensures *y == old(*x);
}

void copy(int32 *to, const int32 *from) {
    owns to[0..1];
    views from[0..1];
    ensures *to == old(*from);
}

void unequal(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    requires i != j;
    owns a[0..n];
    ensures a[i] == old(a[j]);
    ensures a[j] == old(a[i]);
}

void ordered(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    requires j < i;
    owns a[0..n];
}

void wide(int32 *a, uint64 i, uint64 j, uint64 n) {
    requires i < n;
    requires j < n;
    requires n < 1000;
    requires i != j;
    owns a[0..n];
}

void with_first(int32 *a, int32 i, int32 n) {
    requires 0 < i;
    requires i < n;
    owns a[0..n];
}

void neighbours(int32 *a, int32 i, int32 n) {
    requires 0 < i;
    requires i < n;
    owns a[0..n];
}

void written(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    requires i != j;
    owns a[0..n];
} by {
    have separate(memory(a[i]), memory(a[j])) by { close(); }
    step_until(function.exit);
}
```

```expect
pass
```
