# A variable range is returned beside unwritten bytes of variable length

The two buffers are separate clauses, and nothing relates them.

```c filename=t.c
void f(unsigned char *in, unsigned char *out, unsigned long n) {
}
```

```click
verifying "t.c";
void f(uint8* in, uint8* out, uint64 n) {
    requires n < 100;
    owns in[0..n];
    owns uninitialized(out[0..n]);
}
```

```expect
pass
```
