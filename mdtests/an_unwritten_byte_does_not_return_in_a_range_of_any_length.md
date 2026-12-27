# An unwritten byte does not return in a range of any length

As `a_byte_written_again_returns_a_range_of_any_length.md` without the store.

```c filename=t.c
void clear(unsigned char *q) { *q = 1; }
void f(unsigned char *p, unsigned int n) {
    clear(p);
}
```

```click
verifying "t.c";
void clear(uint8* q) {
    consumes *q;
    produces uninitialized(*q);
}
void f(uint8* p, uint32 n) {
    requires 1 <= n and n <= 100;
    owns p[0..n];
}
```

```expect
fail: has not initialized every byte of it
```
