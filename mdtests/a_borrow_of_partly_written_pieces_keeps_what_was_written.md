# A borrow of partly written pieces keeps what was written

`take` leaves `p[4]` unwritten, so `borrow` takes two pieces joined. An `owns uninitialized(...)` clause leaves written bytes written.

```c filename=a_borrow_of_partly_written_pieces_keeps_what_was_written.c
void take(unsigned char *z, int k);
void borrow(unsigned char *z, int k);
int f(unsigned char *p, unsigned char *q, int n) { take(q + 4, 1); borrow(q, 5); return p[1] + p[5]; }
```

```click
verifying "a_borrow_of_partly_written_pieces_keeps_what_was_written.c";
extern void take(uint8* z, int32 k) { requires 0 <= k; consumes z[0..k]; produces uninitialized(z[0..k]); }
extern void borrow(uint8* z, int32 k) { requires 0 <= k; owns uninitialized(z[0..k]); }
int32 f(uint8* p, uint8* q, int32 n) { requires q == p; requires 6 <= n; requires n <= 1000; consumes p[0..n]; } by { step_until(function.exit); }
```

```expect
pass
```
