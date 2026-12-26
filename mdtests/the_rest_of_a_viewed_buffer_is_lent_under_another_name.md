# The rest of a viewed buffer is lent under another name

`w` names a place in `p`, whose view covers what the call reads. The unwritten
buffer is another clause's.

```c filename=lend.c
void look(unsigned char *q, unsigned long n);
int f(unsigned char *p, unsigned char *w, unsigned char *y, unsigned long k, unsigned long n) {
    look(w, n - k);
    return 0;
}
```

```click
verifying "lend.c";

extern void look(uint8* q, uint64 n) { views q[0..n]; }

int32 f(uint8* p, uint8* w, uint8* y, uint64 k, uint64 n) {
    requires k <= n;
    requires n <= 4;
    requires w == p + k;
    views p[0..n];
    consumes uninitialized(y[0..n]);
    ensures result == 0;
}
```

```expect
pass
```
