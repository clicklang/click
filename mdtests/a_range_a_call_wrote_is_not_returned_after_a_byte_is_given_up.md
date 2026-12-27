# A range a call wrote is not returned after a byte is given up

`un` returns `u[0]` unwritten after `fill` wrote it.

```c filename=t.c
void fill(unsigned char *a, unsigned long z);
void un(unsigned char *a);
void f(unsigned char *u, unsigned long n) {
    fill(u, n);
    un(u);
}
```

```click
verifying "t.c";
extern void fill(uint8* a, uint64 z) {
    requires z < 1000;
    consumes uninitialized(a[0..z]);
    produces a[0..z];
}
extern void un(uint8* a) {
    consumes *a;
    produces uninitialized(*a);
}
void f(uint8* u, uint64 n) {
    requires 1 <= n and n < 100;
    consumes uninitialized(u[0..n]);
    produces u[0..n];
} by {
    step();
    have defined(u[0]) by close();
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: has not initialized every byte of it
```
