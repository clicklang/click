# A range filled under another name is written

`z` is `p`, and `fill` writes all that `p` left unwritten.

```c filename=t.c
struct s { int a; int b; };
void fill(struct s *q, unsigned long n);

int f(struct s *p, struct s *z, struct s **o, struct s **oo, unsigned long m, unsigned long n) {
    fill(z, n);
    return z[m].b;
}
```

```click
verifying "t.c";
extern void fill(struct s* q, uint64 n) {
    requires n < 100;
    consumes uninitialized(q[0..n]);
    produces q[0..n];
}

int32 f(struct s* p, struct s* z, struct s** o, struct s** oo, uint64 m, uint64 n) {
    requires m < n and n < 100;
    requires oo == o;
    requires o[0] == p;
    requires z == oo[0];
    owns o[0..1];
    consumes uninitialized(p[0..n]);
    ensures result == result;
} by {
    have z == p by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
