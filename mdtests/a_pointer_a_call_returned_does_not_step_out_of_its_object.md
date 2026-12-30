# A pointer a call returned does not step out of its object

`r` is known to be `a` only by the contract of `id`. `a` has two elements, so
`r + 3` is no address (C11 6.5.6p8).

```c filename=t.c
int *id(int *q) { return q; }

int f(void) {
    int a[2];
    int *r = id(a);
    int *s = r + 3;
    return 0;
}
```

```click
verifying "t.c";

int32* id(int32* q) { ensures result == q; }

int32 f() { ensures result == 0; }
```

```expect
fail: pointer arithmetic left the pointed-to object
```
