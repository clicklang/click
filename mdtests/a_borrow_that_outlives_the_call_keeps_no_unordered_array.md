# a borrow that outlives the call keeps no unordered array

`g` writes `a[i]` and returns a resource that still views `a[j]`. With no known
order, the whole array backs that view, so `a[i]` could not come back beside it
without being owned twice. The call is refused.

```c filename=a_borrow_that_outlives_the_call_keeps_no_unordered_array.c
void g(int *to, const int *from);

void caller(int *a, int i, int j, int n) {
    g(a + i, a + j);
}
```

```click
verifying "a_borrow_that_outlives_the_call_keeps_no_unordered_array.c";

resource cursor(p: const int32 *) {
    views p[0..1];
}

import click::separation;

extern void g(int32 *to, const int32 *from) {
    owns to[0..1];
    views from[0..1] as input;
    produces cursor(from) from input;
}

void caller(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    requires i != j;
    consumes a[0..n];
} by {
    have separate(memory(a[i]), memory(a[j])) by {
        apply(separation::separate_elements(a, i, j));
    }
    step_until(function.exit);
}
```

```expect
fail: cannot produce `cursor(&a[j])` as a borrow from `views a[j]`.
```
