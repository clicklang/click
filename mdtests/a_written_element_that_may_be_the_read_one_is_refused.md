# a written element that may be the read one is refused

Nothing says that `i` and `j` differ, so the call could write the element it
reads.

```c filename=a_written_element_that_may_be_the_read_one_is_refused.c
void g(int *to, const int *from);

void caller(int *a, int i, int j, int n) {
    g(a + i, a + j);
}
```

```click
verifying "a_written_element_that_may_be_the_read_one_is_refused.c";

extern void g(int32 *to, const int32 *from) {
    owns to[0..1];
    views from[0..1];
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
