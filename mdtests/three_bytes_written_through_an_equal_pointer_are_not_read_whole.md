# Three bytes written through an equal pointer are not read whole

Nothing writes `x[3]`, so reading all four bytes of `p[0]` is not defined.

```c filename=t.c
int f(int *p, unsigned char *x) { x[0]=1; x[1]=1; x[2]=1; return *p; }
```

```click
verifying "t.c";
int32 f(int32* p, uint8* x) {
    requires x == (p as (uint8 *));
    consumes uninitialized(p[0..1]);
}
```

```expect
fail: read of uninitialized storage
```
