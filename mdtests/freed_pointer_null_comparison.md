# A freed pointer compared with null is still not null

`free(p)` ends the block and leaves the value of `p` as it was, so `p != 0` is still true. See "Freed pointers keep their value" in `docs/concepts/undefined-behavior.md`.

```c filename=freed_null.c
void *malloc(unsigned long size);
void free(void *ptr);

int f(void) {
    int *p = malloc(sizeof(int));
    if (p == 0) {
        return -1;
    }
    free(p);
    if (p != 0) {
        return 1;
    }
    return 0;
}
```

```click
verifying "freed_null.c";

int f() {
    ensures result == 1 or result == -1;
}
```

```expect
pass
```
