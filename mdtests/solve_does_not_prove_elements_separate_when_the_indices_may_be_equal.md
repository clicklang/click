# close does not prove elements separate when the indices may be equal

`i <= j` leaves `i == j` open, so the two elements may be one cell.

```c filename=solve_does_not_prove_elements_separate_when_the_indices_may_be_equal.c
void f(int *a, int i, int j) {}
```

```click
verifying "solve_does_not_prove_elements_separate_when_the_indices_may_be_equal.c";

void f(int32 *a, int32 i, int32 j) {
    requires i <= j;
    ensures true;
} by {
    have separate(memory(a[i]), memory(a[j])) by { close(); }
}
```

```expect
fail: could not establish `separate(memory(a[i]), memory(a[j]))`
```
