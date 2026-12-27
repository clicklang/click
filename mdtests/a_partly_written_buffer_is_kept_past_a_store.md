# A partly written buffer is kept past a store

The unwritten end starts at a 64-bit variable, right after the written bytes.

```c filename=t.c
int f(unsigned char *buf, unsigned long len, unsigned long cap) {
    int i = 0;
    if (len < cap) {
        buf[len] = 7;
    }
    return i;
}
```

```click
verifying "t.c";
int32 f(uint8* buf, uint64 len, uint64 cap) {
    requires len <= cap;
    requires cap < 100;
    owns buf[0..len];
    owns uninitialized(buf[len..cap]);
    ensures result == 0;
}
```

```expect
pass
```
