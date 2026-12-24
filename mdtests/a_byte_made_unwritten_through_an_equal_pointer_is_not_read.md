# A byte made unwritten through an equal pointer is not read

The write was recorded under `x`, and the call takes the byte back unwritten
under `p`.

```c filename=t.c
void un(unsigned char *q);
int f(unsigned char *p, unsigned char *x) {
    x[1] = 1;
    un(p + 1);
    return p[1];
}
```

```click
verifying "t.c";
extern void un(uint8* q) {
    consumes *q;
    produces uninitialized(*q);
}
int32 f(uint8* p, uint8* x) {
    consumes uninitialized(p[0..2]);
    requires x == p;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
