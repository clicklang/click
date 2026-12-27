# Unwritten bytes of unknown length are not read under another name

`z` is `p`, found through two pointers that are read from memory.

```c filename=unwritten_bytes_of_unknown_length_are_not_read_under_another_name.c
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, int n) {
    return z[3] * 0;
}
```

```click
verifying "unwritten_bytes_of_unknown_length_are_not_read_under_another_name.c";

int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, int32 n) {
    requires pp[0] == p;
    requires qq == pp;
    requires z == qq[0];
    requires 4 <= n and n < 50;
    owns uninitialized(p[0..n]);
    owns pp[0..1];
    ensures result == 0;
}
```

```expect
fail: read of uninitialized storage
```
