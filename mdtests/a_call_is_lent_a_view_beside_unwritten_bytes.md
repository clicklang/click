# A call is lent a view beside unwritten bytes

What `g` reads is held by a clause of its own, so it is none of the unwritten
bytes at `p`.

```c filename=a_call_is_lent_a_view_beside_unwritten_bytes.c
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
verifying "a_call_is_lent_a_view_beside_unwritten_bytes.c";

int32 g(const uint8* a) {
    views a[0..4];
    ensures result == 1;
}

int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z) {
    requires pp[0] == p;
    requires qq == pp;
    requires z != p;
    owns uninitialized(p[0..4]);
    owns pp[0..1];
    views z[0..4];
    ensures result == 1;
}
```

```expect
pass
```
