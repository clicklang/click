# Folding written bytes through an equal pointer needs them written

`buf(z)` says its bytes are written. They are the unwritten bytes of `p`, under
another name.

```c filename=t.c
int f(unsigned char *p, unsigned char *z) { return 0; }
```

```click
resource buf(q: uint8*) { owns q[0..4]; }
verifying "t.c";
int32 f(uint8* p, uint8* z) {
    owns uninitialized(p[0..4]);
    requires z == p;
    ensures result == 0;
} by {
    fold(buf(z));
    unfold(buf(z));
}
```

```expect
fail: holds `z[0..4]` as initialized memory
```
