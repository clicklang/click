# A pointer to a union member stays inside it

`x` is one integer, although the union has room for four. Stepping two past
it leaves the member, as in a struct.

```c filename=a.c
union value {
    int x;
    int w[4];
};

int f(union value *a) {
    int *q = &a->x;
    q[2] = 1;
    return 0;
}
```

```click
verifying "a.c";

int32 f(union value* a) {
    owns *a;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
