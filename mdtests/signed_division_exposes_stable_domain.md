# Signed division and remainder keep their domain when the divisor is known

```c filename=division.c
int32 quotient(int32 x, int32 y) { return x / y; }
int64 remainder_wide(int64 x, int64 y) { return x % y; }
```

```click
verifying "division.c";

int32 quotient(int32 x, int32 y) {
    requires y == 2;
    ensures result == x / y;
} by {
    step() by { close(); }
    close();
}

int64 remainder_wide(int64 x, int64 y) {
    requires y == 2i64;
    ensures result == x % y;
} by {
    step() {
        requires defined(x % y) by close();
    }
    close();
}
```

```expect
pass
```
