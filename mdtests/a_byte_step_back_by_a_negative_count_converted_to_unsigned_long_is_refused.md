# A byte step back by a negative count converted to `unsigned long` is refused

```c filename=t.c
int f(short *a, int n) {
    unsigned char *q = (unsigned char *)(void *)(a + 1) - (unsigned long)n;
    return 0;
}
```

The step starts at byte 2, the end of the array, and a negative `n` moves it past that
end. `n <= 2`, which keeps the step from passing the start, holds and is not owed.

```click
verifying "t.c";

int32 f(int16* a, int32 n) {
    requires n < 0;
    owns a[0..1];
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
