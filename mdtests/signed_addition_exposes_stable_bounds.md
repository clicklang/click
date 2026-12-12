# Signed addition keeps its explicit obligation when the bound is known

```c filename=addition.c
int32 increment(int32 x) { return x + 1; }
int64 increment_wide(int64 x) { return x + 1; }
```

```click
verifying "addition.c";

int32 increment(int32 x) {
    requires x < 2147483647;
    ensures true;
} by {
    step() by { close(); }
    close();
}

int64 increment_wide(int64 x) {
    requires x == 7i64;
    ensures true;
} by {
    step() {
        requires to_integer(x) + 1 <= 9223372036854775807
            and to_integer(x) + 1 >= -9223372036854775808 by close();
    }
    close();
}
```

```expect
pass
```
