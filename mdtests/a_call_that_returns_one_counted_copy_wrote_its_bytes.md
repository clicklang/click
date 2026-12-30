# A call that returns one counted copy wrote its bytes

The call takes one `unwritten(p)` and returns one `written(p)`.

```c filename=a_call_that_returns_one_counted_copy_wrote_its_bytes.c
void write_each(int *q, int k);
int f(int *p) { write_each(p, 1); return p[0]; }
```

```click
verifying "a_call_that_returns_one_counted_copy_wrote_its_bytes.c";

resource written(q: int32*) { owns q[0..1]; }
resource unwritten(q: int32*) { owns uninitialized(q[0..1]); }
extern void write_each(int32* q, int32 k) {
    requires 0 <= k;
    consumes k of unwritten(q);
    produces k of written(q);
}

int32 f(int32* p) {
    consumes 1 of unwritten(p);
} by {
    step_until(function.exit);
}
```

```expect
pass
```
