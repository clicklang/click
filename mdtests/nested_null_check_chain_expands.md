# A six-allocation null-check chain expands

Each failed allocation frees the earlier cells and returns. Only the
empty false arm reaches the next allocation. Expansion writes successive
`branch` tactics at the same depth and checks the resulting proof again.

```c filename=nested_null_check_chain.c
void *malloc(unsigned long size);
void free(void *ptr);

int f(void) {
    int *p0 = malloc(sizeof(int));
    if (p0 == 0) {
        return -1;
    }
    int *p1 = malloc(sizeof(int));
    if (p1 == 0) {
        free(p0);
        return -1;
    }
    int *p2 = malloc(sizeof(int));
    if (p2 == 0) {
        free(p0);
        free(p1);
        return -1;
    }
    int *p3 = malloc(sizeof(int));
    if (p3 == 0) {
        free(p0);
        free(p1);
        free(p2);
        return -1;
    }
    int *p4 = malloc(sizeof(int));
    if (p4 == 0) {
        free(p0);
        free(p1);
        free(p2);
        free(p3);
        return -1;
    }
    int *p5 = malloc(sizeof(int));
    if (p5 == 0) {
        free(p0);
        free(p1);
        free(p2);
        free(p3);
        free(p4);
        return -1;
    }
    free(p0);
    free(p1);
    free(p2);
    free(p3);
    free(p4);
    free(p5);
    return 18;
}
```

```click
verifying "nested_null_check_chain.c";

int f() {
    ensures result == 18 or result == -1;
}
```

```expect
pass
```
