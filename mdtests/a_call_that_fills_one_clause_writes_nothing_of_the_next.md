# A call that fills one clause writes nothing of the next

`fill` writes `buf[0..i]`. `buf[j..n]` starts where that ends, since `i` equals
`j`, and stays unwritten.

```c filename=t.c
void fill(unsigned char *q, unsigned long n);

int f(unsigned char *buf, unsigned long i, unsigned long j, unsigned long n) {
    fill(buf, i);
    return 0;
}
```

```click
verifying "t.c";
extern void fill(uint8* q, uint64 n) {
    consumes uninitialized(q[0..n]);
    produces q[0..n];
}

int32 f(uint8* buf, uint64 i, uint64 j, uint64 n) {
    requires i <= j;
    requires i == j;
    requires j < n and n < 100;
    consumes uninitialized(buf[0..i]);
    consumes uninitialized(buf[j..n]);
    produces buf[j..n];
    ensures result == 0;
}
```

```expect
fail: has not initialized every byte of it
```
