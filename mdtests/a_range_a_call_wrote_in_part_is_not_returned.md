# A range a call wrote in part is not returned

The call wrote `u[0..m]`, and `m < n`. Nothing wrote the rest.

```c filename=t.c
void fill(unsigned char *a, unsigned long z);
void f(unsigned char *u, unsigned long n, unsigned long m) {
    fill(u, m);
}
```

```click
verifying "t.c";
extern void fill(uint8* a, uint64 z) {
    requires z < 1000;
    consumes uninitialized(a[0..z]);
    produces a[0..z];
}
void f(uint8* u, uint64 n, uint64 m) {
    requires n < 100;
    requires m < n;
    consumes uninitialized(u[0..n]);
    produces u[0..n];
}
```

```expect
fail: has not initialized every byte of it
```
