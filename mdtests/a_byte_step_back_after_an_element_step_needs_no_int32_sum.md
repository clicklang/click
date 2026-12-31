# A byte step back after an element step needs no `int32` sum

```c filename=step.c
int f(int *a, int n)
{
    int *b = a + n;
    unsigned char *q = (unsigned char *)(void *)b - n;
    return 0;
}
```

`q` is at byte `n * 4 - n`, between 0 and the end. `n * 4` may be more than an `int32`
holds, and C does not ask that it fits: the exact position decides.

```click
verifying "step.c";

int32 f(int32* a, int32 n) {
    owns a[0..n];
    ensures result == 0;
}
```

```expect
pass
```
