# A call forgets a write that spans an inner pointer

`z` is the middle of `*p`, and the call takes its two bytes back unwritten.

```c filename=t.c
void un(unsigned char *q);
int f(int *p, unsigned char *x, unsigned char *z) {
    *p = 1;
    un(z);
    return *p;
}
```

```click
resource box(q: int32*) {
    owns uninitialized(*q);
}
verifying "t.c";
extern void un(uint8* q) {
    consumes q[0..2];
    produces uninitialized(q[0..2]);
}
int32 f(int32* p, uint8* x, uint8* z) {
    consumes *p;
    requires x == (p as (uint8 *));
    requires z == x + 2;
    ensures result == result;
} by {
    step();
    step();
    fold(box(p));
    unfold(box(p));
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
