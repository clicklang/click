# A freed pointer converts to the integer it did before

`(unsigned long)p` is the address that `p` held before the `free`, which is not zero.

```c filename=freed_cast.c
void *malloc(unsigned long size);
void free(void *ptr);

int f(void) {
    int *p = malloc(sizeof(int));
    if (p == 0) {
        return -1;
    }
    free(p);
    unsigned long address = (unsigned long)p;
    return address != 0ul;
}
```

```click
verifying "freed_cast.c";

int f() {
    ensures result == 1 or result == -1;
}
```

```expect
pass
```
