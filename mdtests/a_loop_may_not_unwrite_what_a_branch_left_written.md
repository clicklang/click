# A loop may not unwrite what a branch left written

The branch may leave `p[0]` unwritten, so the loop starts with `p[1..4]` written. Each pass leaves
all four elements unwritten.

```c filename=a_loop_may_not_unwrite_what_a_branch_left_written.c
void fill(int *q);
void take(int *q);
void take_all(int *q);
int f(int *p, int c) {
    int i = 0;
    fill(p);
    if (c) {
        take(p);
    }
    while (i < 2) {
        i = i + 1;
        fill(p);
        take_all(p);
    }
    return p[1];
}
```

```click
verifying "a_loop_may_not_unwrite_what_a_branch_left_written.c";
extern void fill(int32* q) { consumes uninitialized(q[0..4]); produces q[0..4]; }
extern void take(int32* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
extern void take_all(int32* q) { consumes q[0..4]; produces uninitialized(q[0..4]); }
int32 f(int32* p, int32 c) {
    consumes uninitialized(p[0..4]);
    produces uninitialized(p[0..4]);
} by {
    step();
    step();
    step();
    branch {
        true => { step(); }
        false => { }
    }
    loop {
        decreases 2 - i;
        invariant 0 <= i and i <= 2;
        owns p[0..4];
        maintain by { step(); step(); step(); }
    }
    step_until(function.exit);
}
```

```expect
fail: leaves memory uninitialized
```
