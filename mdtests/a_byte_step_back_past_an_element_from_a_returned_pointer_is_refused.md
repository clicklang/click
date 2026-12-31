# A byte step back past an element from a returned pointer is refused

```c filename=step.c
int *id(int *p) { return p; }

int f(int *a, int n)
{
    int *b = id(a + n);
    unsigned char *q = (unsigned char *)(void *)b - 5;
    return 0;
}
```

For `n == 1` the step leaves `a` at its start.

```click
verifying "step.c";

int32* id(int32* p) { ensures result == p; }

int32 f(int32* a, int32 n) {
    requires 1 <= n;
    owns a[0..n];
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
