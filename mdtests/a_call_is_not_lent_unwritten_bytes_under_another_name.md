# A call is not lent unwritten bytes under another name

`g` reads its input, so `f` must have written it. `z` is `p`, found through
two pointers that are read from memory, and `p` is unwritten.

```c filename=a_call_is_not_lent_unwritten_bytes_under_another_name.c
int g(const unsigned char *a) {
    int r = a[1];
    int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z) {
    return g(z);
}
```

```click
verifying "a_call_is_not_lent_unwritten_bytes_under_another_name.c";

int32 g(const uint8* a) {
    views a[0..4];
    ensures result == 1;
}

int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z) {
    requires pp[0] == p;
    requires qq == pp;
    requires z == qq[0];
    owns uninitialized(p[0..4]);
    owns pp[0..1];
    ensures result == 1;
}
```

```expect
fail: the caller has not initialized every byte
```
