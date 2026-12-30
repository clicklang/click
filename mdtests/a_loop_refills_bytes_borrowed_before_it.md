# A loop refills bytes borrowed before it

`borrow` leaves a record that `p[2]` and `p[3]` are written. `take` ends it, and `fill` hands the bytes back written, which its clause says.

```c filename=a_loop_refills_bytes_borrowed_before_it.c
void take(unsigned char *z, int k);
void borrow(unsigned char *z, int k);
void fill(unsigned char *z, int k);
int f(unsigned char *p) { int r = 0; int i = 0; borrow(p + 2, 2); while (i < 2) { r = p[3]; take(p + 1, 3); fill(p + 1, 3); i = i + 1; } return r; }
```

```click
verifying "a_loop_refills_bytes_borrowed_before_it.c";
extern void take(uint8* z, int32 k) { requires 0 <= k; consumes z[0..k]; produces uninitialized(z[0..k]); }
extern void borrow(uint8* z, int32 k) { requires 0 <= k; owns uninitialized(z[0..k]); }
extern void fill(uint8* z, int32 k) { requires 0 <= k; consumes uninitialized(z[0..k]); produces z[0..k]; }
int32 f(uint8* p) { consumes p[0..4]; produces uninitialized(p[0..4]); } by { step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; } step_until(function.exit); }
```

```expect
pass
```
