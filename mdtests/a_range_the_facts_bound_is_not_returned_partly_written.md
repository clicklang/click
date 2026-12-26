# A range the facts bound is not returned partly written

The facts allow `n == 3`, and the third value was never written.

```c filename=t.c
void f(int *p, unsigned long n) {
    p[0] = 1;
    p[1] = 1;
}
```

```click
verifying "t.c";
void f(int32* p, uint64 n) {
    requires n <= 3;
    consumes uninitialized(p[0..4]);
    produces p[0..n];
    produces uninitialized(p[n..4]);
}
```

```expect
fail: has not initialized every byte of it
```
