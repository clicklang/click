# A freed pointer tested for truth is still true

`if (p)` compares `p` with null, and `free(p)` does not change its value.

```c filename=freed_truth.c
void *malloc(unsigned long size);
void free(void *ptr);

int f(void) {
    int *p = malloc(sizeof(int));
    if (p == 0) {
        return -1;
    }
    free(p);
    if (p) {
        return 1;
    }
    return 0;
}
```

```click
verifying "freed_truth.c";

int f() {
    ensures result == 1 or result == -1;
}
```

```expect
pass
```
