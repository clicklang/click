# A raw output forgets a write through an equal pointer

`weak` borrows a raw view and a raw output, so it may copy the unwritten byte.
Its contract does not say what it copied.

```c filename=t.c
unsigned char *id(unsigned char *l);
void weak(unsigned char *d, const unsigned char *s);
int f(void) {
    unsigned char s, a[2];
    unsigned char *q = id(a);
    q[1] = 1;
    weak(a + 1, &s);
    return q[1];
}
```

```click
verifying "t.c";
extern uint8* id(uint8* l) {
    ensures result == l;
}
extern void weak(uint8* d, const uint8* s) {
    views uninitialized(s[0..1]);
    owns uninitialized(d[0..1]);
}
int32 f() {
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
