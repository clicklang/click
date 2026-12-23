# Clauses guarded on the result account for every allocation

Each function frees what it does not return. `zeroed` returns `calloc` storage,
which is initialized, and `filled` writes its block before returning it.

```c filename=clauses_guarded_on_the_result_account_for_every_allocation.c
int32* pair() {
    int32* z = malloc(4);
    if (z == 0) { return 0; }
    int32* p = malloc(4);
    free(z);
    return p;
}
int32* swap(int32* h) {
    free(h);
    int32* p = malloc(4);
    return p;
}
int32* zeroed() {
    int32* p = calloc(1, 4);
    return p;
}
int32* filled() {
    int32* p = malloc(4);
    if (p == 0) { return 0; }
    *p = 3;
    return p;
}
```

```click
verifying "clauses_guarded_on_the_result_account_for_every_allocation.c";

int32* pair() {
    if result != 0 {
        allocates(result, 4);
        produces uninitialized(result[0..1]);
    }
}

int32* swap(int32* h) {
    consumes allocation(h, 4);
    consumes h[0..1];
    if result != 0 {
        allocates(result, 4);
        produces uninitialized(result[0..1]);
    }
}

int32* zeroed() {
    if result != 0 {
        allocates(result, 4);
        produces result[0..1];
    }
}

int32* filled() {
    if result != 0 {
        allocates(result, 4);
        produces result[0..1];
    }
}
```

```expect
pass
```
