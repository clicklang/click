# An index the facts fix is read where it was written

`i` can only be 4, so `p[4]` is the element just written.

```c filename=an_index_the_facts_fix_is_read_where_it_was_written.c
int f(int *p, int i) { p[i] = 1; return p[4]; }
```

```click
verifying "an_index_the_facts_fix_is_read_where_it_was_written.c";

int32 f(int32* p, int32 i) {
    requires 4 <= i and i <= 4;
    consumes uninitialized(p[0..6]);
    ensures result == 1;
} by {
    step_until(function.exit);
}
```

```expect
pass
```
