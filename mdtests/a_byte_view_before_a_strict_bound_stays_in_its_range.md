# A strict byte bound keeps a byte view in its range

```c filename=run.c
int f(int *y, int n, int i) {
    unsigned char *p = (unsigned char *)(void *)y + i;
    return 0;
}
```

```click
verifying "run.c";

int32 f(int32* y, int32 n, int32 i) {
    views y[0..n];
    requires 0 <= n and n <= 100;
    requires 0 <= i and i < n * 4;
    ensures result == 0;
}
```

```expect
pass
```
