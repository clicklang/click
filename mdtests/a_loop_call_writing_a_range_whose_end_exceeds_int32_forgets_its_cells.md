# A loop call writing a range whose end exceeds int32 forgets its cells

`put` writes 9 to `p[5]`, so `f` returns 9 when `n` is 1. The range ends at
`q + 2147484000`, whose 32-bit index is negative and seemed to lie inside the
`q[0..1]` the function's contract lets the loop write.

```c filename=wrap.c
void take(uint8 *q);
void give(uint8 *q);
void put(uint8 *p);
int32 f(uint8 *q, int32 n) {
    take(q);
    uint8 *p = q + 2147483000;
    p[5] = 1;
    int32 i = 0;
    while (i < n) {
        put(p);
        i = i + 1;
    }
    int32 r = p[5];
    give(q);
    return r;
}
```

```click
verifying "wrap.c";

extern void take(uint8* q) {
    owns q[0..1];
    produces (q + 2147483000)[0..1000];
}
extern void give(uint8* q) { consumes (q + 2147483000)[0..1000]; }
extern void put(uint8* p) {
    owns p[0..1000];
    ensures p[5] == 9u8;
}
int32 f(uint8* q, int32 n) {
    requires 0 <= n;
    requires separate(memory((q + 2147483000)[0..1000]), memory(q[0..1]));
    owns q[0..1];
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
}
```

```expect
fail: the loop body may write memory the function gained after it was entered
```
