# The block next to a freed block is still compared

`b` starts where the block at `p` ends. Its address is the freed block's one-past-the-end address, but `b` points to live memory, so comparing it with null after `free(p)` is allowed.

```c filename=a_live_neighbour_of_a_freed_block_is_compared.c
void free(void *ptr);

int h(int *p, int *b) {
    free(p);
    if (b == 0) {
        return 1;
    }
    return 0;
}
```

```click
verifying "a_live_neighbour_of_a_freed_block_is_compared.c";

int32 h(int32* p, int32* b) {
    requires b == p + 1;
    consumes p[0..1];
    consumes allocation(p, 4);
    views b[0..1];
    ensures 0 <= result;
}
```

```expect
pass
```
