# A buffer is returned after another is wiped

`p` and `y` are held together when `y` is wiped, so `p`'s bytes stay written and
the contract's return of `p[0..n]` holds. `y` is given up unwritten.

```c filename=a_buffer_is_returned_after_another_is_wiped.c
void wipe(unsigned char *q, unsigned long a, unsigned long b);

int wipes_a_fixed_length(unsigned char *p, unsigned char *y, unsigned long n) {
    wipe(y, 0, 4);
    return 0;
}

int wipes_a_variable_length(unsigned char *p, unsigned char *y, unsigned long n,
                            unsigned long m) {
    wipe(y, 0, m);
    return 0;
}
```

```click
verifying "a_buffer_is_returned_after_another_is_wiped.c";

extern void wipe(uint8* q, uint64 a, uint64 b) {
    consumes q[a..b];
    produces uninitialized(q[a..b]);
}

int32 wipes_a_fixed_length(uint8* p, uint8* y, uint64 n) {
    owns p[0..n];
    consumes y[0..4];
    ensures result == 0;
}

int32 wipes_a_variable_length(uint8* p, uint8* y, uint64 n, uint64 m) {
    owns p[0..n];
    consumes y[0..m];
    ensures result == 0;
}
```

```expect
pass
```
