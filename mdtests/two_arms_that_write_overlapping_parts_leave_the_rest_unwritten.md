# Two arms that write overlapping parts leave the rest unwritten

A call fills `p[2..5]` in one arm and a store writes `p[3]` in the other,
so `p[2]` is written in only one.

```c filename=t.c
void fill(int *q);
int f(int *p, int c) {
    if (c) { fill(p + 2); } else { p[3] = 1; }
    return p[2];
}
```

```click
verifying "t.c";
extern void fill(int32* q) { consumes uninitialized(q[0..3]); produces q[0..3]; }
int32 f(int32* p, int32 c) {
    consumes uninitialized(p[0..6]);
    produces uninitialized(p[0..6]);
} by {
    branch {
        true => { step(); }
        false => { step(); }
    }
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
