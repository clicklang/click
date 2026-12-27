# Unwritten bytes are not returned through two stored names

`q` is `p`, but only through `o[0]` and `oo[0]`. Nothing wrote `p[2]`.

```c filename=t.c
void f(unsigned char *p, unsigned char *q, unsigned char **o, unsigned char **oo) {
    p[0] = 1;
    p[1] = 1;
    p[3] = 1;
}
```

```click
verifying "t.c";
void f(uint8* p, uint8* q, uint8** o, uint8** oo) {
    views o[0..1];
    requires oo == o;
    requires o[0] == p;
    requires q == oo[0];
    consumes uninitialized(p[0..4]);
    produces q[0..4];
}
```

```expect
fail: has not initialized every byte of it
```
