# A signed bound alone does not bound a step back

`(z as int64) < (n as int64)` also holds for a `z` whose signed reading is
negative, and `t - z` is then past the end.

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
    requires (z as int64) < (n as int64);
    views p[0..n];
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
