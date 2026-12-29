# two borrowed elements that may coincide are refused

Nothing says that `i` and `j` differ, so the call could borrow one element
twice. The refusal names the separation the caller has to prove.

```c filename=two_borrowed_elements_that_may_coincide_are_refused.c
void both(int *x, int *y);

void caller(int *a, int i, int j, int n) {
    both(a + i, a + j);
}
```

```click
verifying "two_borrowed_elements_that_may_coincide_are_refused.c";

extern void both(int32 *x, int32 *y) {
    owns x[0..1];
    owns y[0..1];
}

void caller(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j < n;
    owns a[0..n];
}
```

```expect
fail: separate(memory(((a + i) as (int32 *))[0..1]), memory(((a + j) as (int32 *))[0..1]))
```
