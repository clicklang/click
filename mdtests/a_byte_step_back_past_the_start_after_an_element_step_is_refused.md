# A byte step back past the start after an element step is refused

```c filename=step.c
int f(int *a, int n)
{
    int *b = a + n;
    unsigned char *q = (unsigned char *)(void *)b - 5 * n;
    return 0;
}
```

`q` is at byte `n * 4 - 5 * n`, before the array when `n` is positive.

```click
verifying "step.c";

int32 f(int32* a, int32 n) {
    requires 1 <= n and n <= 1000;
    owns a[0..n];
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
