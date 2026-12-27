# A byte stored at one index leaves another unwritten

Nothing says `j` is `i`, and no other element of `a` was written.

```c filename=back.c
unsigned char *back(unsigned char *b, unsigned char *u, int n) {
    return b;
}

int f(int i, int j, int n) {
    unsigned char a[4];
    unsigned char *q;
    q = back(a, a + n, n);
    q[i] = 5;
    return q[j];
}
```

```click
verifying "back.c";
uint8* back(uint8* b, uint8* u, int32 n) {
    requires b + n == u;
    ensures result + n == u;
}
int32 f(int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < 4;
    requires 0 <= j;
    requires j < 4;
    requires 0 <= n;
    requires n <= 4;
    ensures 0 <= result;
}
```

```expect
fail: undefined behavior: read of uninitialized storage
```
