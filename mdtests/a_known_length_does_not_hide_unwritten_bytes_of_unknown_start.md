# A known length does not hide unwritten bytes of unknown start

`z` is `p`, found through two pointers that are read from memory. Both unwritten
ranges are written from `p`, and `z[1]` is in the first.

```c filename=a_known_length_does_not_hide_unwritten_bytes_of_unknown_start.c
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, unsigned long m) {
    int i = 0; i = z[1]; return 0;
}
```

```click
verifying "a_known_length_does_not_hide_unwritten_bytes_of_unknown_start.c";
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, uint64 m) {
    owns pp[0..1];
    requires qq == pp;
    requires pp[0] == p;
    requires z == qq[0];
    requires m == 1;
    owns uninitialized(p[m..4]);
    owns uninitialized(p[0..1]);
    ensures result == 0;
}
```

```expect
fail: read of uninitialized storage
```
