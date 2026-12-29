# A borrow in one branch keeps the written bytes

One branch borrows `p[1]` and `p[2]`, so the two name the written bytes differently where they meet. Both show `p[0..3]` written.

```c filename=a_borrow_in_one_branch_keeps_the_written_bytes.c
void take(unsigned char *z, int k);
void borrow(unsigned char *z, int k);
int f(unsigned char *p, int s) { if (s) { borrow(p + 1, 2); } else { } return p[2]; }
```

```click
verifying "a_borrow_in_one_branch_keeps_the_written_bytes.c";
extern void take(uint8* z, int32 k) { requires 0 <= k; consumes z[0..k]; produces uninitialized(z[0..k]); }
extern void borrow(uint8* z, int32 k) { requires 0 <= k; owns uninitialized(z[0..k]); }
int32 f(uint8* p, int32 s) { consumes p[0..3]; consumes uninitialized(p[3..4]); consumes p[4..6]; } by { branch { true => { step(); } false => { } } step_until(function.exit); }
```

```expect
pass
```
