# A parameter equal to a freed parameter is refused

`requires r == p` makes `free(p)` end the block `r` points to. The comparison is refused although only `p` was freed.

```c filename=a_freed_pointer_a_precondition_equates_is_refused.c
void free(void *ptr);

int h(int *p, int *r) {
    free(p);
    if (r == 0) {
        return 1;
    }
    return 0;
}
```

```click
verifying "a_freed_pointer_a_precondition_equates_is_refused.c";

int32 h(int32* p, int32* r) {
    requires r == p;
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation: its value is indeterminate after the free
  operation: `r == 0`
```
