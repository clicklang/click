# A step back by a narrowed index

`z` is at most `n`, which is a nonnegative `int`, so `(int)z` is `z`.

```c filename=step.c
int step(int *p, int n, unsigned long z) {
    unsigned char *end = (unsigned char *)(void *)(p + n);
    unsigned char *r = end - (int)z;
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
