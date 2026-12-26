# Written bytes are passed by a call of bounded length

The facts fix the length: the call passes `b[1]` alone, which was written.

```c filename=t.c
void g(unsigned char *q, unsigned long s, unsigned long n) { if (s < n) { unsigned char t = q[s]; } }
int f(unsigned char **pp, unsigned char **qq, unsigned char *b, unsigned long m, unsigned long k, unsigned long h) {
    int i = 0;
    b[1] = 5;
    g(b, k, m);
    return 0;
}
```

```click
verifying "t.c";
void g(uint8* q, uint64 s, uint64 n) {
    requires s <= n;
    owns q[s..n];
    ensures 0 == 0;
}
int32 f(uint8** pp, uint8** qq, uint8* b, uint64 m, uint64 k, uint64 h) {
    owns pp[0..1];
    requires qq == pp;
    requires h == 2;
    requires m == h;
    requires k == 1;
    owns uninitialized(b[1..3]);
    ensures result == 0;
}
```

```expect
pass
```
