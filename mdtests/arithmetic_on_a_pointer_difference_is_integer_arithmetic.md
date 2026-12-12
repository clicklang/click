# Arithmetic on a pointer difference is integer arithmetic

`e - p` for two pointers is their element distance, an `int64`. Lowering
once gave the difference the pointee type of `e`, so `(e - p) - 6i64` was
evaluated as pointer arithmetic, every path was dropped, and `have` reported
only "the kernel lowering produced 0 paths, not one". Multiplication, which
has no pointer form, already lowered.

```c filename=arithmetic_on_a_pointer_difference_is_integer_arithmetic.c
long f(const unsigned char *p, const unsigned char *e) { return e - p; }
```

```click
verifying "arithmetic_on_a_pointer_difference_is_integer_arithmetic.c";

int64 f(const uint8 * p, const uint8 * e) {
    requires p != 0 and e != 0 and same_allocation(p, e);
    requires 6i64 <= e - p and e - p < 100i64;
    ensures result - 6i64 >= 0i64;
} by {
    have (e - p) + 0i64 == e - p by { close(); }
    have (e - p) - 6i64 >= 0i64 by { close(); }
}
```

```expect
pass
```
