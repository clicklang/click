# A byte returned unwritten when other memory is held is not read

The function also holds `*k`, which the call does not touch.

```c filename=t.c
void un(unsigned char *q);
int f(unsigned char *p, int *k) {
    p[1] = 1;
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
int32 f(uint8* p, int32* k) {
    owns k[0..1];
    consumes uninitialized(p[0..2]);
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
