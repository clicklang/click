# Signed left shifts retain the unsigned count in their overflow check

`shift32`'s overflow check compares `n` with the unsigned shift
`2147483647u32 >> (d & 31u32)`, while its requirement `n <= (2147483647 >> d)`
compares two `int32` values and so stays an `int32` comparison. The step
links the two shifts explicitly: the masked count is `d`, and the unsigned and
signed shifts of `2147483647` have the same value.

```c filename=arithmetic.c
int32 shift32(int32 n, uint32 d) { return n << d; }
int64 shift64(int64 n, uint64 d) { return n << d; }
```

```click
verifying "arithmetic.c";

int32 shift32(int32 n, uint32 d) {
    requires d < 31u32;
    requires n >= 0;
    requires n <= (2147483647 >> d);
    ensures true;
} by {
    step() by {
        have (d & 31u32) == d by close();
        have to_integer(2147483647u32 >> (d & 31u32)) == to_integer(2147483647 >> d) by close();
        close();
    }
    close();
}

int64 shift64(int64 n, uint64 d) {
    requires d < 63u64;
    requires n >= 0i64;
    requires to_integer(n) <= to_integer(9223372036854775807u64 >> d);
    ensures true;
}

theorem unsigned_count_mask(d: uint32) {
    requires d < 32u32;
    ensures (d & 31u32) == d by close();
}
```

```expect
pass
```
