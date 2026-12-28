# An input is read beside an unwritten output buffer

The output bytes are held through a pointer loaded from memory. No fact says
the input meets them, so each clause's storage is its own and the input's
bytes are written, although the stored pointer is wider than the byte read.

```c filename=read.c
int read_first(const unsigned char *in, unsigned long n, unsigned char **out) {
    return in[6];
}
int read_after_a_store(const unsigned char *in, unsigned long n, unsigned char **out) {
    unsigned char length = 0;
    length = 12;
    return in[6];
}
int read_after_an_output(const unsigned char *in, unsigned long n, unsigned char **out) {
    const unsigned char *second = 0;
    unsigned char *o = *out;
    o[0] = 1;
    second = in + 6;
    return second[0];
}
```

```click
verifying "read.c";
int32 read_first(const uint8* in, uint64 n, uint8** out) {
    requires 12u64 <= n;
    views in[0u64..n];
    owns out[0..1];
    owns uninitialized(out[0][0..4]);
    ensures result == (in[6] as int32);
}
int32 read_after_a_store(const uint8* in, uint64 n, uint8** out) {
    requires 12u64 <= n;
    views in[0u64..n];
    owns out[0..1];
    owns uninitialized(out[0][0..4]);
    ensures result == (in[6] as int32);
}
int32 read_after_an_output(const uint8* in, uint64 n, uint8** out) {
    requires 12u64 <= n;
    views in[0u64..n];
    owns out[0..1];
    owns uninitialized(out[0][0..4]);
    ensures result == (in[6] as int32);
}
```

```expect
pass
```
