# Bytes written after unfolding through an equal pointer are passed whole

The body is opened before the writes, so one byte is recorded under `p` and the
other under `x`. The call needs both.

```c filename=t.c
void g(short *q);
int f(short *p, unsigned char *x) { x[0] = 5; x[1] = 5; g(p); return 0; }
```

```click
resource box(q: int16*) { owns uninitialized(q[0..1]); }
verifying "t.c";
extern void g(int16* q) { views q[0..1]; ensures 0 == 0; }
int32 f(int16* p, uint8* x) {
    consumes uninitialized(x[0..2]);
    requires x == (p as (uint8 *));
    ensures result == 0;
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
