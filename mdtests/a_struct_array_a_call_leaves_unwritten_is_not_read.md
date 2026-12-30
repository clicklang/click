# A struct array a call leaves unwritten is not read

`trash` consumes `q[0..n]` as written bytes and produces the same range as
`uninitialized(...)`. The returned range is the consumed one, but its bytes may
hold no value now.

```c filename=t.c
struct s { int a; int b; };
void trash(struct s *q, int n);

int f(struct s *p, int m, int n) {
    trash(p, n);
    return p[m].b;
}
```

```click
verifying "t.c";

extern void trash(struct s* q, int32 n) {
    requires 0 <= n and n < 100;
    consumes q[0..n];
    produces uninitialized(q[0..n]);
}

int32 f(struct s* p, int32 m, int32 n) {
    requires 0 <= m and m < n and n < 100;
    consumes p[0..n];
    produces uninitialized(p[0..n]);
    ensures true;
} by {
    step();
    step();
    close();
}
```

```expect
fail: read of uninitialized storage
```
