# `deduce` reads a literal beside an observed difference

The goal's `to_integer(5552u64)` is raised as the Integer `5552`. `deduce` still
reads the comparison as one of `uint64` values, for a literal above 2^63 too.

```click
import click::integer;
theorem difference_keeps_a_lower_bound(o: uint64, l: uint64) {
    requires l - 5552u64 <= o;
    requires 5552u64 <= l;
    requires to_integer(l - 5552u64) <= to_integer(o - 5552u64);
    requires 5552u64 <= o;
    requires o <= 9223372036854775807u64;
    ensures to_integer(5552u64) <= to_integer(o - (l - 5552u64)) by {
        deduce(
            l - 5552u64 <= o,
            to_integer(l - 5552u64) <= to_integer(o - 5552u64),
            5552u64 <= o,
            o <= 9223372036854775807u64
        );
    }
}

theorem difference_keeps_a_high_lower_bound(o: uint64, l: uint64) {
    requires 7u64 <= l;
    requires l - 7u64 <= o;
    requires to_integer(l - 7u64) <= to_integer(o - 9223372036854775809u64);
    requires 9223372036854775809u64 <= o;
    ensures to_integer(9223372036854775809u64) <= to_integer(o - (l - 7u64)) by {
        deduce(
            l - 7u64 <= o,
            to_integer(l - 7u64) <= to_integer(o - 9223372036854775809u64),
            9223372036854775809u64 <= o
        );
    }
}
```

```expect
pass
```
