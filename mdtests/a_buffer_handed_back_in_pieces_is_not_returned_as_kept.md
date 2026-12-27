# A buffer a call hands back in pieces is not returned as kept

`ini` takes the whole buffer and hands most of it back unwritten, so `f` cannot
say it only borrowed it: `top` would read a byte it lost.

```c filename=t.c
void spl(unsigned char *q, int n) { return; }
void ini(unsigned char *q, int n) { q[0] = 1; }
int f(int *w, unsigned char **out, unsigned char **pp, unsigned char *a, unsigned char *b, unsigned char *c, unsigned char *d) {
    *w = 1;
    ini(a + 1, 4);
    int r = d[0];
    int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
int top(int *w, unsigned char **out, unsigned char **pp, unsigned char *a, unsigned char *b, unsigned char *c, unsigned char *d) {
    a[2] = 7;
    f(w, out, pp, a, b, c, d);
    return a[2];
}
```

```click
verifying "t.c";

void spl(uint8* q, int32 n) {
    requires 2 <= n;
    consumes uninitialized(q[0..n]);
    produces uninitialized(q[0..1]);
    produces uninitialized(q[1..n]);
}
void ini(uint8* q, int32 n) {
    requires 2 <= n;
    consumes uninitialized(q[0..n]);
    produces q[0..1];
    produces uninitialized(q[1..n]);
}
int32 f(int32* w, uint8** out, uint8** pp, uint8* a, uint8* b, uint8* c, uint8* d) {
    owns w[0..1];
    owns out[0..1];
    owns pp[0..1];
    requires out[0] + 2 == d + 2;
    owns uninitialized(a[1..5]);
    owns out[0][0..4];
    ensures result == 1;
}
int32 top(int32* w, uint8** out, uint8** pp, uint8* a, uint8* b, uint8* c, uint8* d) {
    owns w[0..1];
    owns out[0..1];
    owns pp[0..1];
    requires out[0] + 2 == d + 2;
    owns uninitialized(a[1..5]);
    owns out[0][0..4];
}
```

```expect
fail: the function borrows `uninitialized(
```
