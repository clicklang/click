# A byte a call returns unwritten is not read beside another resource

`x` equals `p` directly, and `f` also holds a view of an unrelated `int`. The
write to `x[1]` before `un` is not evidence for the read after it.

```c filename=t.c
void un(unsigned char *q);
int f(unsigned char *p, unsigned char *x, int *k) {
    x[1] = 1;
    un(p + 1);
    return x[1];
}
```

```click
verifying "t.c";

extern void un(uint8* q) {
    consumes *q;
    produces uninitialized(*q);
}

int32 f(uint8* p, uint8* x, int32* k) {
    requires x == p;
    views k[0..1];
    consumes uninitialized(p[0..2]);
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
