# A pointer equated with the freed one in both branches is refused

Each branch sets `r` to a pointer equal to `p`. Both paths free the block after the branches, and `r` is refused.

```c filename=a_freed_pointer_equated_in_both_branches_is_refused.c
void free(void *ptr);

int *id(int *x) { return x; }

int h(int *p, int c) {
    int *r = p;
    if (c) {
        r = id(p);
    } else {
        r = id(p);
    }
    free(p);
    if (r == 0) {
        return 1;
    }
    return 0;
}
```

```click
verifying "a_freed_pointer_equated_in_both_branches_is_refused.c";

int32* id(int32* x) {
    ensures result == x;
}

int32 h(int32* p, int32 c) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation: its value is indeterminate after the free
  operation: `r == 0`
```
