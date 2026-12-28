# A loop may lose bytes a later write produces

Every pass leaves the byte lost and only the store after the loop writes it.
The contract says the function gives the byte back written, so no pass owes it.

```c filename=t.c
void take(unsigned char *a);
void fill(unsigned char *a) {
    int j = 0;
    while (j < 2) { a[0] = 1; take(a); j = j + 1; }
    a[0] = 2;
}
```

```click
verifying "t.c";
extern void take(uint8* a) {
    consumes a[0..1];
    produces uninitialized(a[0..1]);
}
void fill(uint8* a) {
    consumes uninitialized(a[0..1]);
    produces a[0..1];
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= j; invariant j <= 2; decreases 2 - j; }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
