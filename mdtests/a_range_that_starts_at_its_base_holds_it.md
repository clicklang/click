# A range that starts at its base holds it

The control for `a_range_whose_start_wraps_does_not_hold_its_base.md`: the same
read, where the range starts at `b` itself.

```c filename=t.c
int f(long *b, int n) {
    void *v = b;
    unsigned char *c = v;
    return *c;
}
```

```click
verifying "t.c";
int32 f(int64 *b, int32 n) {
    views b[n..n + 1];
    requires n == 0;
    ensures true;
}
```

```expect
pass
```
