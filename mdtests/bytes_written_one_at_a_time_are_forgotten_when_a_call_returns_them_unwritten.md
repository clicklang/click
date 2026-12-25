# Bytes written one at a time are forgotten when a call returns them unwritten

The bytes of `*p` are written through `x`, and the call takes them back under
`p`.

```c filename=t.c
void un(int *q);
int f(int *p, unsigned char *x) {
    x[0] = 1;
    x[1] = 1;
    x[2] = 1;
    x[3] = 1;
    un(p);
    return *p;
}
```

```click
verifying "t.c";
extern void un(int32* q) {
    consumes *q;
    produces uninitialized(*q);
}
int32 f(int32* p, uint8* x) {
    consumes uninitialized(p[0..1]);
    requires x == (p as (uint8 *));
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
