# A call of variable length is not lent unwritten bytes

`z` is `p`, found through two pointers that are read from memory, and `p` is
unwritten. How many bytes `g` is lent is known only from facts.

```c filename=a_call_of_variable_length_is_not_lent_unwritten_bytes.c
int g(const unsigned char *a, unsigned int n) {
    int r = a[1];
    int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, unsigned int m) {
    return g(z, m);
}
```

```click
verifying "a_call_of_variable_length_is_not_lent_unwritten_bytes.c";

int32 g(const uint8* a, uint32 n) {
    requires n == 4;
    views a[0..n];
    ensures result == 1;
}
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, uint32 m) {
    requires pp[0] == p;
    requires qq == pp;
    requires z == qq[0];
    requires m == 4;
    owns uninitialized(p[0..4]);
    owns pp[0..1];
    ensures result == 1;
}
```

```expect
fail: the caller has not initialized every byte
```
