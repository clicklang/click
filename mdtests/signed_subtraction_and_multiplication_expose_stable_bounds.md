# Signed subtraction and multiplication retain explicit safety proofs

Exact operand facts discharge the bounds while both steps expose their
original operation's bounds to a written proof.

```c filename=arithmetic.c
int32 decrement(int32 x) { return x - 1; }
int64 double_value(int64 x) { return x * 2; }
```

```click
verifying "arithmetic.c";

int32 decrement(int32 x) {
    requires x == 7;
    ensures result == 6;
} by {
    step() by {
        close();
    }
    close();
}

int64 double_value(int64 x) {
    requires x == 7i64;
    ensures result == 14i64;
} by {
    step() {
        requires to_integer(x) * 2 <= 9223372036854775807 and
                 to_integer(x) * 2 >= -9223372036854775808 by close();
    }
    close();
}
```

```expect
pass
```
