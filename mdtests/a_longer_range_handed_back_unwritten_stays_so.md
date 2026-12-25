# A longer range handed back unwritten stays so

`lose` leaves `p[0..m]` unwritten, past the end of the entry clause. `fill` then
writes only `p[0..n]`.

```c filename=t.c
void fill(unsigned char *q, unsigned long n);
void lose(unsigned char *q, unsigned long n);

int f(unsigned char *p, unsigned long n, unsigned long m) {
    fill(p, n);
    lose(p, m);
    fill(p, n);
    return 0;
}
```

```click
verifying "t.c";
extern void fill(uint8* q, uint64 n) {
    consumes uninitialized(q[0..n]);
    produces q[0..n];
}
extern void lose(uint8* q, uint64 n) {
    consumes q[0..n];
    produces uninitialized(q[0..n]);
}

int32 f(uint8* p, uint64 n, uint64 m) {
    requires 1 <= n and n < m and m < 100;
    consumes uninitialized(p[0..n]);
    consumes p[n..m];
    produces p[0..m];
    ensures result == 0;
}
```

```expect
fail: has not initialized every byte of it
```
