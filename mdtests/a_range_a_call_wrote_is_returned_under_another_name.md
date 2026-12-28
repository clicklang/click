# A range a call wrote is returned under another name

`p` is `u` through the index `z`. The proof states the bytes written under `p`.

```c filename=t.c
void fill(unsigned char *a, unsigned long z);
void f(unsigned char *p, unsigned char *u, unsigned long n, long z) {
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
void f(uint8* p, uint8* u, uint64 n, int64 z) {
    requires n < 100;
    requires z == 0;
    requires u == p + z;
    consumes uninitialized(u[0..n]);
    produces p[0..n];
} by {
    have u == p by close();
    step();
    have forall (k: uint64) { 0 <= k and k < n implies defined(p[k]) } by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
