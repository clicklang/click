# new ownership cannot overlap a borrowed array

The call borrows `a[i]` and `a[j]` and also claims to hand over the element
after `a[i]`. The caller gets its whole array back, which may already hold that
element, so the claim is refused rather than owned twice. That it is separate from the
two borrowed elements is not enough.

```c filename=new_ownership_cannot_overlap_a_borrowed_array.c
void both(int *x, int *y);

void caller(int *a, int i, int j, int n) {
    both(a + i, a + j);
}
```

```click
verifying "new_ownership_cannot_overlap_a_borrowed_array.c";

import click::separation;

extern void both(int32 *x, int32 *y) {
    owns x[0..1];
    owns y[0..1];
    produces x[1..2];
}

void caller(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    requires i != j;
    requires separate(memory((a + i)[1..2]), memory((a + i)[0..1]) * memory((a + j)[0..1]));
    owns a[0..n];
} by {
    have separate(memory(a[i]), memory(a[j])) by {
        apply(separation::separate_elements(a, i, j));
    }
    step_until(function.exit);
}
```

```expect
fail: separate(memory(((a + i) as (int32 *))[1..2]), memory((a as (int32 *))[0..n]))
```
