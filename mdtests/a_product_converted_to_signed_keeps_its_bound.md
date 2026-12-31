# A product converted to a signed type keeps its bound

`z` is at most 1000, so `z * 4` fits in `long` and the conversion keeps it.

```c filename=step.c
int step(int *p, int n, unsigned long z) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *r = b + (long)(z * 4);
    return 0;
}
```

```click
verifying "step.c";
int32 step(int32* p, int32 n, uint64 z) {
    requires 0 <= n;
    requires n <= 1000;
    requires z <= (n as uint64);
    views p[0..n];
    ensures result == 0;
}
```

```expect
pass
```
