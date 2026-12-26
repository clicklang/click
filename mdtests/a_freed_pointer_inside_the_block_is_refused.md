# A pointer into the middle of a freed block is refused

`r` equals `p + 1`, inside the four-element block that `free(p)` ends.

```c filename=a_freed_pointer_inside_the_block_is_refused.c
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
verifying "a_freed_pointer_inside_the_block_is_refused.c";

int32 h(int32* p, int32* r) {
    requires r == p + 1;
    consumes p[0..4];
    consumes allocation(p, 16);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation: its value is indeterminate after the free
  operation: `r == 0`
```
