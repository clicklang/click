# `deduce` refuses a bound one above the difference

The premises allow a difference of exactly 5552, so 5553 is not a bound.

```click
import click::integer;
theorem difference_keeps_a_lower_bound(o: uint64, l: uint64) {
    requires l - 5552u64 <= o;
    requires 5552u64 <= l;
    requires to_integer(l - 5552u64) <= to_integer(o - 5552u64);
    requires 5552u64 <= o;
    requires o <= 9223372036854775807u64;
    ensures to_integer(5553u64) <= to_integer(o - (l - 5552u64)) by {
        deduce(
            l - 5552u64 <= o,
            to_integer(l - 5552u64) <= to_integer(o - 5552u64),
            5552u64 <= o,
            o <= 9223372036854775807u64
        );
    }
}
```

```expect
fail: `deduce` could not prove the current goal from only its listed premises
```
