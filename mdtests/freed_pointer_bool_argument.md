# A freed pointer passed to a `_Bool` parameter converts to true

The call converts `p` by testing it against null. `free(p)` does not change its value.

```c filename=freed_bool_argument.c
void *malloc(unsigned long size);
void free(void *ptr);

int present(_Bool flag) {
    return flag;
}

int f(void) {
    int *p = malloc(sizeof(int));
    if (p == 0) {
        return -1;
    }
    free(p);
    return present(p);
}
```

```click
verifying "freed_bool_argument.c";

int present(bool flag) {
    ensures result == flag as int32;
}

int f() {
    ensures result == 1 or result == -1;
}
```

```expect
pass
```
