# Written bytes are passed under a name the proof states equal

`c` is `b` through `pp` and `qq`. The `have` puts the two names together, so the
write to `b[1]` counts for `c[1]`.

```c filename=t.c
void g(unsigned char *q, unsigned long s, unsigned long n) { if (s < n) { unsigned char t = q[s]; } }
int f(unsigned char **pp, unsigned char **qq, unsigned char *b, unsigned char *c, unsigned long m, unsigned long k, unsigned long h) {
    int i = 0;
    b[1] = 5;
    g(c, k, m);
    return 0;
}
```

```click
verifying "t.c";
void g(uint8* q, uint64 s, uint64 n) {
    requires s <= n;
    owns q[s..n];
    ensures 0 == 0;
}
int32 f(uint8** pp, uint8** qq, uint8* b, uint8* c, uint64 m, uint64 k, uint64 h) {
    owns pp[0..1];
    requires qq == pp;
    requires pp[0] == b;
    requires qq[0] == c;
    requires h == 2;
    requires m == h;
    requires k == 1;
    owns uninitialized(b[1..3]);
    ensures result == 0;
} by {
    have c == b by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
