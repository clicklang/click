# Bytes written through an equal pointer are read whole

Each byte of `p[0]` is written through `x`, so reading all four at once is defined.

```c filename=t.c
int f(int *p, unsigned char *x) { x[0]=1; x[1]=1; x[2]=1; x[3]=1; return *p; }
```

```click
verifying "t.c";
int32 f(int32* p, uint8* x) {
    requires x == (p as (uint8 *));
    consumes uninitialized(p[0..1]);
}
```

```expect
pass
```
