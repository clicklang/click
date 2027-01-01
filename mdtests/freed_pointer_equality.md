# Two copies of a freed pointer are equal

`q` is a copy of `p`, and neither changes when the block is freed. This is not a comparison with a newer block: see
`docs/concepts/c-model-differences.md` for that one.

```c filename=freed_equal.c
void *malloc(unsigned long size);
void free(void *ptr);

int f(void) {
    int *p = malloc(sizeof(int));
    if (p == 0) {
        return -1;
    }
    int *q = p;
    free(p);
    return q == p;
}
```

```click
verifying "freed_equal.c";

int f() {
    ensures result == 1 or result == -1;
}
```

```expect
pass
```
