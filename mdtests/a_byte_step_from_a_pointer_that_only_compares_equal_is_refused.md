# A byte step from a pointer that only compares equal is refused

```c filename=step.c
int f(int *a, int *p, int n)
{
    unsigned char *q = (unsigned char *)(void *)p - 1;
    return 0;
}
```

`p` may start an object that lies right after `a`. An equal address does not make the step
back one inside `a`.

```click
verifying "step.c";

int32 f(int32* a, int32* p, int32 n) {
    requires 1 <= n;
    requires address(p) == address(a + n);
    owns a[0..n];
    owns p[0..1];
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
