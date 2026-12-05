# A folded unsigned shift refuses an incorrect result

The goal compares two `uint32` values, so it is a `uint32` comparison. After
the rewrite its operands compute to `2684354560u32` and `2684354561u32`, and
the refusal names the decided goal, `false`, rather than the two values.

```click
theorem cast_shift(x: uint64) {
    requires x == 1753877967969059832u64;
    ensures (182457789u32 << ((0u32 - (x >> 59u64) as uint32) & 31u32)) == 2684354561u32 by {
        rewrite(x, 1753877967969059832u64);
        close();
    }
}
```

```expect
fail: could not establish `false`
```
