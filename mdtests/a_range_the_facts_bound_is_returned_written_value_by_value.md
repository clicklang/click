# A range the facts bound is returned written value by value

The facts say `n <= 2`, so the two stores fill the longest range `p[0..n]` can be.

```c filename=t.c
void f(int *p, unsigned long n) {
    p[0] = 1;
    p[1] = 1;
}
```

```click
verifying "t.c";
void f(int32* p, uint64 n) {
    requires n <= 2;
    consumes uninitialized(p[0..4]);
    produces p[0..n];
    produces uninitialized(p[n..4]);
}
```

```expect
pass
```
