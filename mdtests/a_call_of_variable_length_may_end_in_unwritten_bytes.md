# A call of variable length may end in unwritten bytes

`f` owns all eight bytes at `p` but wrote only the first four. `o[0]` is `p`.

```c filename=a_call_of_variable_length_may_end_in_unwritten_bytes.c
int g(const unsigned char *a, unsigned long n) {
    if (n > 1) { int r = a[1]; return r * 0 + 1; }
    return 1;
}
int f(unsigned char *p, unsigned char **o, unsigned long m) {
    return g(o[0], m);
}
```

```click
verifying "a_call_of_variable_length_may_end_in_unwritten_bytes.c";

int32 g(const uint8* a, uint64 n) {
    views a[0..n];
    ensures result == 1;
}
int32 f(uint8* p, uint8** o, uint64 m) {
    requires m == 8;
    requires o[0] == p;
    owns o[0..1];
    owns p[0..4];
    owns uninitialized(p[4..8]);
    ensures result == 1;
}
```

```expect
fail: the caller has not initialized every byte
```
