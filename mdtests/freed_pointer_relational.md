# Pointers made inside a block are ordered after it is freed

`p` and `end` were both made while the block was live, and keep their values and their order.

```c filename=freed_less.c
void *malloc(unsigned long size);
void free(void *ptr);

int f(void) {
    int *p = malloc(2 * sizeof(int));
    if (p == 0) {
        return -1;
    }
    int *end = p + 1;
    free(p);
    return p < end;
}
```

```click
verifying "freed_less.c";

int f() {
    ensures result == 1 or result == -1;
}
```

```expect
pass
```
