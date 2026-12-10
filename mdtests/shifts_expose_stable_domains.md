# Shift bounds remain available to explicit proofs when the count is known

```c filename=shifts.c
unsigned int shift_word(unsigned int x, unsigned int n) { return x >> n; }
int64 shift_signed(int64 x, int64 n) { return x << n; }
```

```click
verifying "shifts.c";

uint32 shift_word(uint32 x, uint32 n) {
    requires n == 2u32;
    ensures result == x >> n;
} by {
    step() by { close(); }
    close();
}

int64 shift_signed(int64 x, int64 n) {
    requires x == 3i64;
    requires n == 2i64;
    ensures result == 12i64;
} by {
    step() by { close(); }
    close();
}
```

```expect
pass
```
