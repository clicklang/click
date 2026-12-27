# An equality learned in one branch does not free the other pointer

`b == p` is tested before the free. On the path where they differ `b` stays usable, and on the path where they are equal the function returns before using it.

```c filename=an_equality_in_one_branch_does_not_free_the_other_pointer.c
void free(void *ptr);

int h(int *p, int *b) {
    if (p == b) {
        free(p);
        return 2;
    }
    free(p);
    if (b == 0) {
        return 1;
    }
    return 0;
}
```

```click
verifying "an_equality_in_one_branch_does_not_free_the_other_pointer.c";

int32 h(int32* p, int32* b) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires p == b or address(p) != address(b);
    ensures 0 <= result;
}
```

```expect
pass
```
