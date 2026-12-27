# A range of any length a call wrote is returned

The call returns every byte of `u[0..n]` written, and so may `f`.

```c filename=t.c
void fill(unsigned char *a, unsigned long z);
void f(unsigned char *u, unsigned long n) {
    fill(u, n);
}
```

```click
verifying "t.c";
extern void fill(uint8* a, uint64 z) {
    requires z < 1000;
    consumes uninitialized(a[0..z]);
    produces a[0..z];
}
void f(uint8* u, uint64 n) {
    requires 1 <= n and n < 100;
    consumes uninitialized(u[0..n]);
    produces u[0..n];
}
```

```expect
pass
```
