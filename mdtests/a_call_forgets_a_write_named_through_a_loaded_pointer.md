# A call forgets a write named through a loaded pointer

`x` and `p` are equal only through the pointer both match in memory.

```c filename=t.c
void un(unsigned char *q);
int f(unsigned char *p, unsigned char *x, unsigned char **o) {
    p[1] = 1;
    un(x + 1);
    return p[1];
}
```

```click
verifying "t.c";
extern void un(uint8* q) {
    consumes *q;
    produces uninitialized(*q);
}
int32 f(uint8* p, uint8* x, uint8** o) {
    consumes uninitialized(p[0..2]);
    views o[0..1];
    requires x == o[0];
    requires o[0] == p;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
