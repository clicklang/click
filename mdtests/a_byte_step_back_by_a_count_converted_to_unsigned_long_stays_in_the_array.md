# A byte step back by a count converted to `unsigned long` stays in the array

```c filename=t.c
int f(short *a, int n) {
    unsigned char *q = (unsigned char *)(void *)(a + 1) - (unsigned long)n;
    return 0;
}
```

The step starts at byte 2, the end of the array, and ends between byte 0 and byte 2.

```click
verifying "t.c";

int32 f(int16* a, int32 n) {
    requires 0 <= n and n <= 2;
    owns a[0..1];
    ensures result == 0;
}
```

```expect
pass
```
