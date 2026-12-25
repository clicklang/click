# Bytes written after unfolding through an equal pointer are read whole

The body is opened before the writes, so the first is recorded under `p` and
the second under `x`. Together they cover the element.

```c filename=t.c
int f(short *p, unsigned char *x) { x[0] = 5; x[1] = 5; return p[0]; }
```

```click
resource box(q: int16*) { owns uninitialized(q[0..1]); }
verifying "t.c";
int32 f(int16* p, uint8* x) {
    consumes uninitialized(x[0..2]);
    requires x == (p as (uint8 *));
    ensures result == result;
} by {
    fold(box(p));
    unfold(box(p));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
