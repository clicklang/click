# A loop entered with an unwritten byte may not unwrite the others

`p[3]` is unwritten before the loop, so the clause over `p[0..n]` promises nothing of it. That
does not excuse a pass that leaves `p[0..3]` unwritten too: the loop head still takes them as
written, and `p[0]` is read after the loop.

```c filename=a_loop_entered_with_an_unwritten_byte_may_not_unwrite_the_others.c
void take(unsigned char *p, int n);
void give(unsigned char *p, int n);
void look(unsigned char *p, int n);
int f(unsigned char *p, int n) {
    int j;
    take(p + 3, 1);
    j = 0;
    while (j < 3) {
        take(p, 3);
        look(p + 3, 1);
        j = j + 1;
    }
    return p[0];
}
```

```click
verifying "a_loop_entered_with_an_unwritten_byte_may_not_unwrite_the_others.c";
extern void take(uint8* p, int32 n) { requires 0 <= n; consumes p[0..n]; produces uninitialized(p[0..n]); }
extern void give(uint8* p, int32 n) { requires 0 <= n; consumes uninitialized(p[0..n]); produces p[0..n]; }
extern void look(uint8* p, int32 n) { requires 0 <= n; owns uninitialized(p[0..n]); }
int32 f(uint8* p, int32 n) {
    consumes p[0..n];
    requires 12 <= n;
} by {
    step(); step(); step();
    loop { decreases 3 - j; invariant 0 <= j and j <= 3; owns p[0..n]; }
    step_until(function.exit);
    close();
}
```

```expect
fail: the loop body leaves memory uninitialized that was initialized at the loop head
```
