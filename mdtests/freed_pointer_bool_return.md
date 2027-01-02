# A freed pointer returned from a `_Bool` function converts to true

The return converts `p` by testing it against null. `free(p)` does not change its value.

```c filename=freed_bool_return.c
void *malloc(unsigned long size);
void free(void *ptr);

_Bool f(void) {
    int *p = malloc(sizeof(int));
    if (p == 0) {
        return 0;
    }
    free(p);
    return p;
}
```

```click
verifying "freed_bool_return.c";

bool f() {
    ensures result == true or result == false;
}
```

```expect
pass
```
