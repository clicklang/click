# An if does not change type when its guard closes

Substituting a constant for `b` closes the guard of `c`. It keeps the
`uint32` reading `c` was proved for, so a negative `x` is no contradiction.

```c filename=identity.c
int g(int x) { return x; }
```

```click
verifying "identity.c";

theorem c(x: int32, b: int32) {
    ensures 0 <= to_integer(if b == 1 { x } else { 0u32 });
}

theorem neg(x: int32) {
    requires x < 0;
    ensures 0 == 1 by { apply(c(x, 1)); close(); }
}

int32 g(int32 x) {
    requires x < 0;
    ensures result == 7;
} by { step_until(function.exit); apply(neg(x)); close(); }
```

```expect
fail: could not establish `0 == 1`
```
