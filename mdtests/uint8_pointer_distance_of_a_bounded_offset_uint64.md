# The pointer-distance axiom applies to any offset that fits in `ptrdiff_t`

The control for `uint8_pointer_distance_of_offset_uint64_needs_a_ptrdiff_offset.md`:
with the bound on a symbolic `k`, the distance is `k`.

```click
import click::integer;

theorem bounded_offset(p: uint8*, q: uint8*, k: uint64) {
    requires p != 0 and q != 0;
    requires same_allocation(p, q);
    requires q == p + k;
    requires k <= 9223372036854775807u64;
    ensures to_integer(q - p) == to_integer(k) by {
        apply(integer::uint8_pointer_distance_of_offset_uint64(p, q, k));
        close();
    }
}
```

```expect
pass
```
