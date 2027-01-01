# Pointers made inside a block are subtracted after it is freed

`p` and `end` were both made while the block was live, so their distance is still `1`.

```c filename=freed_diff.c
void *malloc(unsigned long size);
void free(void *ptr);

int f(void) {
    int *p = malloc(2 * sizeof(int));
    if (p == 0) {
        return -1;
    }
    int *end = p + 1;
    free(p);
    return (int)(end - p);
}
```

```click
verifying "freed_diff.c";

int f() {
    ensures result == 1 or result == -1;
}
```

```expect
pass
```
