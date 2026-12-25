# A loop exit keeps borrowed bytes lost

The path that leaves by `break` lost the byte, and the one that ends the loop did
not. After the loop it may be lost.

```c filename=t.c
void take(unsigned char *a);
void borrow(unsigned char *a, int c) {
    int j = 0;
    while (j < 2) {
        if (c) { a[0] = 1; take(a); break; }
        j = j + 1;
    }
}
```

```click
verifying "t.c";
extern void take(uint8* a) {
    consumes a[0..1];
    produces uninitialized(a[0..1]);
}
void borrow(uint8* a, int32 c) {
    owns uninitialized(a[0..1]);
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= j; invariant j <= 2; decreases 2 - j; }
    step_until(function.exit);
    close();
}
```

```expect
fail: the function borrows `uninitialized(a[0])`, and a call it made returned bytes of it unwritten that the function's caller may have written; write them again before returning
```
