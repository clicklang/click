# A byte a call returns unwritten is not read through an equal pointer

The program writes `x[1]`, and `un` then hands the same byte back unwritten. The
earlier write is not evidence for the read after the call. `x` equals `p`
through the pointer stored in `o[0]`.

```c filename=t.c
void un(unsigned char *q);
int f(unsigned char *p, unsigned char *x, unsigned char **o) {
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

int32 f(uint8* p, uint8* x, uint8** o) {
    requires x == o[0];
    requires o[0] == p;
    views o[0..1];
    consumes uninitialized(p[0..2]);
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
