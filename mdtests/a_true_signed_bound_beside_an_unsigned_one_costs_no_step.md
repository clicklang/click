# A true signed bound beside an unsigned one

`z <= n` shows the step. The signed bound follows from it and must not hide it.

```c filename=step.c
int before_end(int *p, unsigned long n, unsigned long z) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *t = b + (n * 4);
    unsigned char *r = t - z;
    return 0;
}
```

```click
verifying "step.c";
int32 before_end(int32* p, uint64 n, uint64 z) {
    requires n <= 1000u64;
    requires z <= n;
    requires (z as int64) < (n as int64);
    views p[0..n];
    ensures result == 0;
}
```

```expect
pass
```
