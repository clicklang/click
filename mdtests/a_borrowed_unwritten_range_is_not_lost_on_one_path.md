# A borrowed unwritten range is not lost on one path

Only one arm lets the byte go, so after the join it may be unwritten.

```c filename=t.c
void take(unsigned char *a);
void borrow(unsigned char *a, int c) { a[0] = 1; if (c) { take(a); } }
```

```click
verifying "t.c";
extern void take(uint8* a) {
    consumes a[0..1];
    produces uninitialized(a[0..1]);
}
void borrow(uint8* a, int32 c) {
    owns uninitialized(a[0..1]);
}
```

```expect
fail: the function borrows `uninitialized(a[0])`, and a call it made returned bytes of it unwritten that the function's caller may have written; write them again before returning
```
