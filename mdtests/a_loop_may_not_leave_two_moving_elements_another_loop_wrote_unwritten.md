# A loop may not leave two moving elements another loop wrote unwritten

The first loop writes `p[0..n]`. Each pass of the second leaves `p[j + 1]` unwritten.

```c filename=a_loop_may_not_leave_two_moving_elements_another_loop_wrote_unwritten.c
void lend(unsigned char *p, int n);
void take(unsigned char *p, int n);
int f(unsigned char *p, int n) { int i = 0; while (i < n) { p[i] = 7; i = i + 1; } int j = 0; while (j < 3) { take(p + j, 2); p[j] = 1; j = j + 1; } return p[3]; }
```

```click
verifying "a_loop_may_not_leave_two_moving_elements_another_loop_wrote_unwritten.c";
extern void lend(uint8* p, int32 n) { requires 0 <= n; owns p[0..n]; }
extern void take(uint8* p, int32 n) { requires 0 <= n; consumes p[0..n]; produces uninitialized(p[0..n]); }
int32 f(uint8* p, int32 n) { requires 12 <= n; requires n <= 1000; consumes uninitialized(p[0..n]); produces p[0..n]; } by { step_until(loop(0).entry); loop { decreases to_integer(n) - to_integer(i); invariant 0 <= i and i <= n; invariant forall (k: int32) { 0 <= k and k < i implies defined(p[k]) }; owns p[0..n]; initialize by close(); maintain by { step(); step(); close(); } } step(); step(); loop { decreases 3 - j; invariant 0 <= j and j <= 3; } step_until(function.exit); close(); }
```

```expect
fail: the loop body leaves memory uninitialized that was initialized at the loop head
```
