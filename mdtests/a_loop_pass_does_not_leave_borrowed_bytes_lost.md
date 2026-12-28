# A loop pass does not leave borrowed bytes lost

The loop head stands for every pass and says only that the function has not
written the byte. A pass that lost it would leave no trace after the loop.

```c filename=t.c
void take(unsigned char *a);
void borrow(unsigned char *a) {
    int j = 0;
    while (j < 2) { a[0] = 1; take(a); j = j + 1; }
}
```

```click
verifying "t.c";
extern void take(uint8* a) {
    consumes a[0..1];
    produces uninitialized(a[0..1]);
}
void borrow(uint8* a) {
    owns uninitialized(a[0..1]);
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= j; invariant j <= 2; decreases 2 - j; }
    step_until(function.exit);
    close();
}
```

```expect
fail: a call in the loop body returned bytes unwritten that the function's caller may have written
```
