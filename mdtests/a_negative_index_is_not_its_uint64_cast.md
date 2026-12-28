# A negative index is not its uint64 cast

`p - 1` and `p + 18446744073709551615` differ in C, so the law that relates an
`int32` index to its `uint64` cast needs the index to be nonnegative.

```click
import click::integer;
theorem negative_index(p: uint8*, i: int32) {
    requires i < 10;
    ensures p + i == p + (i as uint64) by {
        apply(integer::uint8_pointer_add_int32_as_uint64(p, i));
    }
}
```

```expect
fail: 0 <= i
```
