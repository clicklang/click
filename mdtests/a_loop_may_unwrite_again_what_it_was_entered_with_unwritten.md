# A loop may unwrite again what it was entered with unwritten

`p[2..6]` is unwritten before the loop. Each pass writes it and gives it up again in two pieces,
which the loop head already takes as unwritten.

```c filename=a_loop_may_unwrite_again_what_it_was_entered_with_unwritten.c
void take(unsigned char *p, int n);
void give(unsigned char *p, int n);
void look(unsigned char *p, int n);
int f(unsigned char *p, int n) {
    int j;
    take(p + 2, 4);
    j = 0;
    while (j < 3) {
        give(p + 2, 4);
        take(p + 2, 2);
        take(p + 4, 2);
        j = j + 1;
    }
    return p[0];
}
```

```click
verifying "a_loop_may_unwrite_again_what_it_was_entered_with_unwritten.c";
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
pass
```
