# Adjacent ranges wider than the address space are refused

`p[0..1]` and `p[1..2305843009213693953]` together span more than 2^64 bytes, so
the last element of the second is the first range again.

```click
import click::separation;
theorem wide(p: uint64*) {
    ensures separate(memory(p[0u64..1u64]), memory(p[1u64..2305843009213693953u64])) by {
        apply(separation::separate_adjacent_ranges(p, 0u64, 1u64, 2305843009213693953u64));
        close();
    }
}
```

```expect
fail: theorem `click::separation::separate_adjacent_ranges` has an unproved obligation
```
