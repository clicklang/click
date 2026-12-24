# A local split at a named length is whole again when its lifetime ends

A call that views `size(n) + 1` elements of a local splits its storage there.
The pieces are the whole local again when the lifetime ends, also when the
elements are wider than a byte, and when a later call splits the first piece at
`1`, another spelling of the same length.

```c filename=split.c
void look(int *s, unsigned long n);
void look_bytes(unsigned char *s, unsigned long n);
void set(unsigned char *s, unsigned long n);

int wide(void) {
    int x[3];
    x[0] = 1;
    look(x, 0);
    return x[0];
}

int twice(void) {
    unsigned char x[4];
    x[0] = 1;
    look_bytes(x, 0);
    set(x, 0);
    return x[0];
}
```

```click
verifying "split.c";

resource ints(p: int32*, n: uint64) { owns p[0..n + 1u64]; }
resource bytes(p: uint8*, n: uint64) { owns p[0..n + 1u64]; }
function size(n: uint64) -> uint64 { n }

extern void look(int32* s, uint64 n) { views ints(s, size(n)); }
extern void look_bytes(uint8* s, uint64 n) { views bytes(s, size(n)); }
extern void set(uint8* s, uint64 n) {
    owns s[0..n + 1u64];
    ensures s[0] == 7u8;
}

int32 wide() { ensures result == 1; } by {
    step();
    step();
    have size(0u64) == 0u64 by { reveal(size(0u64)); close(); }
    step_until(function.exit);
    close();
}

int32 twice() { ensures result == 7; } by {
    step();
    step();
    have size(0u64) == 0u64 by { reveal(size(0u64)); close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
