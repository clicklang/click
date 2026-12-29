# A loop may not leave a byte it lost beside a borrow

`take` leaves `p[1]` and `p[2]` unwritten, and the pass writes only `p[2]` back. The next pass reads `p[1]`.

```c filename=a_loop_may_not_leave_a_byte_it_lost_beside_a_borrow.c
void take(unsigned char *z, int k);
void borrow(unsigned char *z, int k);
int f(unsigned char *p) { int r = 0; int i = 0; while (i < 2) { r = p[1]; take(p + 1, 2); borrow(p + 2, 2); p[2] = 1; i = i + 1; } return r; }
```

```click
verifying "a_loop_may_not_leave_a_byte_it_lost_beside_a_borrow.c";
extern void take(uint8* z, int32 k) { requires 0 <= k; consumes z[0..k]; produces uninitialized(z[0..k]); }
extern void borrow(uint8* z, int32 k) { requires 0 <= k; owns uninitialized(z[0..k]); }
int32 f(uint8* p) { consumes p[0..4]; produces uninitialized(p[0..4]); } by { step(); step(); step(); step(); loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns p[0..4]; } step_until(function.exit); }
```

```expect
fail: loop state join
```
