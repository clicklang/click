# A byte of an unwritten variable range is not returned through two stored names

`q` is `p`, but only through `o[0]` and `oo[0]`, and the unwritten range has a variable length. Nothing wrote `p[0]`.

```c filename=t.c
void f(unsigned char *p, unsigned char *q, unsigned char **o, unsigned char **oo, unsigned long n) {
}
```

```click
verifying "t.c";
void f(uint8* p, uint8* q, uint8** o, uint8** oo, uint64 n) {
    requires 1 <= n and n <= 4;
    views o[0..1];
    requires oo == o;
    requires o[0] == p;
    requires q == oo[0];
    consumes uninitialized(p[0..n]);
    produces q[0..1];
}
```

```expect
fail: has not initialized every byte of it
```
