# The pointer-distance axiom needs an offset that fits in `ptrdiff_t`

`q - p` is a signed 64-bit value, so it is never an offset above
9223372036854775807. `integer::uint8_pointer_distance_of_offset_uint64` used
to state the distance for every `uint64` offset, and its conclusion bounded an
arbitrary `k`. It now requires the bound instead of supplying it. The control,
with the bound as a premise, is
`uint8_pointer_distance_of_a_bounded_offset_uint64.md`.

```click
import click::integer;

theorem signed_distance_fits(d: int64) {
    ensures to_integer(d) <= 9223372036854775807 by { close(); }
}
theorem every_offset_fits(p: uint8*, q: uint8*, k: uint64) {
    requires p != 0 and q != 0;
    requires same_allocation(p, q);
    requires q == p + k;
    ensures to_integer(k) <= 9223372036854775807 by {
        apply(integer::uint8_pointer_distance_of_offset_uint64(p, q, k));
        apply(signed_distance_fits(q - p));
        close();
    }
}
```

```expect
fail: requirement 4 `k <= 9223372036854775807u64` with k = k instantiates to k <= 9223372036854775807u64
```
