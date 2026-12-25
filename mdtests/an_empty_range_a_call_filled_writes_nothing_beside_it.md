# An empty range a call filled writes nothing beside it

`m` equals `j`, so `fill` is given no bytes. `buf[j..n]` starts at the same
address and stays unwritten.

```c filename=t.c
void fill(unsigned char *q, int a, int b);

int f(unsigned char *buf, int j, int m, int n) {
    fill(buf, j, m);
    return 0;
}
```

```click
verifying "t.c";
extern void fill(uint8* q, int32 a, int32 b) {
    requires 0 <= a and a <= b;
    consumes uninitialized(q[a..b]);
    produces q[a..b];
}

int32 f(uint8* buf, int32 j, int32 m, int32 n) {
    requires 0 <= j;
    requires m == j;
    requires j < n and n < 100;
    consumes buf[0..j];
    consumes uninitialized(buf[j..n]);
    produces buf[j..n];
    ensures result == 0;
}
```

```expect
fail: has not initialized every byte of it
```
