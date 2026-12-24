# A narrowed `uint64` difference is raised at its own sign

The goal's difference wraps as `uint32` and is then read as `int32`. Raised as
a signed difference of `n as int32`, it would be another term, and `deduce`
could not use the first listed premise.

```click
import click::integer;
theorem narrowed_predecessor(n: uint64) {
    requires 1 <= ((n as uint32) as int32);
    requires 1u64 <= n;
    requires to_integer((((n - 1u64) as uint32) as int32)) == to_integer(((n as uint32) as int32) - 1);
    ensures 0 <= (((n - 1u64) as uint32) as int32) by deduce(
        to_integer((((n - 1u64) as uint32) as int32)) == to_integer(((n as uint32) as int32) - 1),
        1 <= ((n as uint32) as int32)
    );
}
```

```expect
pass
```
