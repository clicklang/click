# The rest of a buffer filled by a call is written

`fill` writes all of `buf[len..cap]`, the only unwritten part.

```c filename=t.c
void fill(unsigned char *q, unsigned long a, unsigned long b);

int f(unsigned char *buf, unsigned long len, unsigned long cap) {
    fill(buf, len, cap);
    return 0;
}
```

```click
verifying "t.c";
extern void fill(uint8* q, uint64 a, uint64 b) {
    requires a <= b;
    consumes uninitialized(q[a..b]);
    produces q[a..b];
}

int32 f(uint8* buf, uint64 len, uint64 cap) {
    requires len < cap and cap < 100;
    consumes buf[0..len];
    consumes uninitialized(buf[len..cap]);
    produces buf[0..cap];
    ensures result == 0;
}
```

```expect
pass
```
