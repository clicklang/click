# A buffer wiped under another name is not returned

`z` is `p`, so the second call leaves `p[0..n]` unwritten, and the contract's
return of it as written memory is false.

```c filename=a_buffer_wiped_under_another_name_is_not_returned.c
void wipe(unsigned char *q, unsigned long a, unsigned long b);

int f(unsigned char *p, unsigned char *z, unsigned char *y, unsigned long n) {
    wipe(y, 0, 4);
    wipe(z, 0, n);
    return 0;
}
```

```click
verifying "a_buffer_wiped_under_another_name_is_not_returned.c";

extern void wipe(uint8* q, uint64 a, uint64 b) {
    consumes q[a..b];
    produces uninitialized(q[a..b]);
}

int32 f(uint8* p, uint8* z, uint8* y, uint64 n) {
    requires z == p;
    owns p[0..n];
    consumes y[0..4];
    ensures result == 0;
}
```

```expect
fail: has not initialized every byte
```
