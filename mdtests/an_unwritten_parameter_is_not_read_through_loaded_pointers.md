# A parameter reached through two equal cells is the unwritten one

```c filename=t.c
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z) {
    int r = z[1];
    int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
```

```click
verifying "t.c";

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
fail: read of uninitialized storage
```
