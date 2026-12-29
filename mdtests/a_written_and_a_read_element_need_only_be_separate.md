# a written and a read element need only be separate

`copy` writes `a[i]` and reads `a[j]`. The caller proves the two separate, in no
known order, and has the whole array back afterwards. Elements that are only
read may be one cell, so `same` asks for no separation, and `clear` asks only that
the written element is separate from each read one.

```c filename=a_written_and_a_read_element_need_only_be_separate.c
void copy(int *to, const int *from) { *to = *from; }
int same(const int *x, const int *y) { return *x == *y; }
void clear(int *to, const int *x, const int *y) { *to = 0; }

void written_and_read(int *a, int i, int j, int n) {
    copy(a + i, a + j);
    copy(a + j, a + i);
    a[i] = 1;
}

void keeps_the_read_element(int *a, int i, int j, int n) {
    copy(a + i, a + j);
}

int both_read(int *a, int i, int j, int n) {
    int equal = same(a + i, a + j);
    a[j] = 1;
    return equal;
}

int both_read_wide(int *a, unsigned long i, unsigned long j, unsigned long n) {
    return same(&a[i], &a[j]);
}

void two_read_may_meet(int *a, int i, int j, int k, int n) {
    clear(a + i, a + j, a + k);
}
```

```click
verifying "a_written_and_a_read_element_need_only_be_separate.c";

import click::separation;

void copy(int32 *to, const int32 *from) {
    owns to[0..1];
    views from[0..1];
    ensures *to == old(*from);
}

int32 same(const int32 *x, const int32 *y) {
    views x[0..1];
    views y[0..1];
}

void clear(int32 *to, const int32 *x, const int32 *y) {
    owns to[0..1];
    views x[0..1];
    views y[0..1];
}

void written_and_read(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    requires i != j;
    owns a[0..n];
    ensures a[i] == 1;
} by {
    have separate(memory(a[i]), memory(a[j])) by {
        apply(separation::separate_elements(a, i, j));
    }
    step_until(function.exit);
}

void keeps_the_read_element(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    requires i != j;
    owns a[0..n];
    ensures a[i] == old(a[j]);
    ensures a[j] == old(a[j]);
} by {
    have separate(memory(a[i]), memory(a[j])) by {
        apply(separation::separate_elements(a, i, j));
    }
    step_until(function.exit);
}

int32 both_read(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    owns a[0..n];
}

int32 both_read_wide(int32 *a, uint64 i, uint64 j, uint64 n) {
    requires i < n;
    requires j < n;
    requires n < 1000;
    owns a[0..n];
}

void two_read_may_meet(int32 *a, int32 i, int32 j, int32 k, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    requires 0 <= k;
    requires k < n;
    requires i != j;
    requires i != k;
    owns a[0..n];
} by {
    have separate(memory(a[i]), memory(a[j])) by {
        apply(separation::separate_elements(a, i, j));
    }
    have separate(memory(a[i]), memory(a[k])) by {
        apply(separation::separate_elements(a, i, k));
    }
    step_until(function.exit);
}
```

```expect
pass
```
