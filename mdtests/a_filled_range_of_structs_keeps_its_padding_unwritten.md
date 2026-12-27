# A filled range of structs keeps its padding unwritten

`fill` writes the fields of `p[0..n]`. Byte 1 of `p[0]` is padding, which
nothing wrote.

```c filename=t.c
struct s { char a; int b; };
void fill(struct s *q, unsigned long n);

int f(struct s *p, unsigned long n) {
    unsigned char *c = (unsigned char *)(void *)p;
    fill(p, n);
    return c[1];
}
```

```click
verifying "t.c";
extern void fill(struct s* q, uint64 n) {
    requires n < 100;
    consumes uninitialized(q[0..n]);
    produces q[0..n];
}

int32 f(struct s* p, uint64 n) {
    requires 1 <= n and n < 100;
    consumes uninitialized(p[0..n]);
    produces p[0..n];
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
