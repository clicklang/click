# A partial `memset` does not write the whole range

The last byte of `p[1]` was never written.

```c filename=t.c
struct s { int a; int b; };
void *memset(void *p, int c, unsigned long n);
void *memcpy(void *d, const void *s, unsigned long n);
void f(int *p) { memset(p, 0, 7); }
```

```click
verifying "t.c";

resource wp(p: int32*) {
    owns p[0..2];
}

void f(int32* p) {
    consumes uninitialized(p[0..2]);
    produces wp(p);
} by {
    step_until(function.exit);
    have forall (k: uint64) {
        0u64 <= k and k < 7u64 implies defined((p as (uint8*))[k])
    } by {
        close();
    }
    fold(wp(p));
    close();
}
```

```expect
fail: as initialized memory, but
```
