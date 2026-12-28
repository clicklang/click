# An unknown start does not hide unwritten bytes of known length

`z` is `p`, found through two pointers that are read from memory. Both unwritten
ranges are written from `p`.

```c filename=an_unknown_start_does_not_hide_unwritten_bytes_of_known_length.c
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, unsigned long m) {
    int i = 0; i = z[1]; return 0;
}
```

```click
verifying "an_unknown_start_does_not_hide_unwritten_bytes_of_known_length.c";
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, uint64 m) {
    owns pp[0..1];
    requires qq == pp;
    requires pp[0] == p;
    requires z == qq[0];
    requires m == 3;
    owns uninitialized(p[0..3]);
    owns uninitialized(p[m..4]);
    ensures result == 0;
}
```

```expect
fail: read of uninitialized storage
```
