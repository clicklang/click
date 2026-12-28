# A borrowed range of any length is not returned lost

The length is known only at the call. What `take` returns is lost whatever it is.

```c filename=t.c
void fill(unsigned char *a, unsigned long n);
void take(unsigned char *a, unsigned long n);
void borrow(unsigned char *a, unsigned long n) { fill(a, n); take(a, n); }
```

```click
verifying "t.c";
extern void fill(uint8* a, uint64 n) {
    requires n < 100;
    consumes uninitialized(a[0..n]);
    produces a[0..n];
}
extern void take(uint8* a, uint64 n) {
    requires n < 100;
    consumes a[0..n];
    produces uninitialized(a[0..n]);
}
void borrow(uint8* a, uint64 n) {
    requires n < 50;
    owns uninitialized(a[0..n]);
}
```

```expect
fail: a call it made returned bytes of it unwritten
```
