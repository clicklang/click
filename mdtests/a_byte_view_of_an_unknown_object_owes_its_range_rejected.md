# A byte view of an unknown object owes its range

No clause says how large the object of `y` is.

```c filename=run.c
int f(int *y, int i) {
    unsigned char *p = (unsigned char *)(void *)y + i;
    return 0;
}
```

```click
verifying "run.c";

int32 f(int32* y, int32 i) { ensures result == 0; }
```

```expect
fail: pointer arithmetic left the pointed-to object
```
