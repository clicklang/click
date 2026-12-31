# A byte step from a returned pointer with two possible places is refused

```c filename=step.c
int *pick(int *p, int *r) { return r; }

int f(int *a, int *c, int n)
{
    int *b = pick(a + n, c);
    unsigned char *q = (unsigned char *)(void *)b - 1;
    return 0;
}
```

`b` may be `c`, and then the step is before the start of `c`.

```click
verifying "step.c";

int32* pick(int32* p, int32* r) { ensures result == p or result == r; }

int32 f(int32* a, int32* c, int32 n) {
    requires 1 <= n;
    owns a[0..n];
    owns c[0..1];
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
