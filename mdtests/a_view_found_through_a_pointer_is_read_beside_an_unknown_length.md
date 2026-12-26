# A view found through a pointer is read beside an unknown length

```c filename=a_view_found_through_a_pointer_is_read_beside_an_unknown_length.c
int f(unsigned char *p, unsigned char **o, int n) {
    return o[0][1] * 0;
}
```

```click
verifying "a_view_found_through_a_pointer_is_read_beside_an_unknown_length.c";

int32 f(uint8* p, uint8** o, int32 n) {
    requires 8 <= n and n < 50;
    owns uninitialized(p[0..n]);
    owns o[0..1];
    views o[0][0..4];
    ensures result == 0;
}
```

```expect
pass
```
