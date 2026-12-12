# A pointer word as a `uint64` call argument is refused by name

A `uint64` call compared with another word, `uint64_wrapping_add(address(p),
1u64) == address(p) + 1`, needs a native carrier for the call. A call's
argument that is a complete pointer word, `address(p)`, has none yet: the
`uint64` call carrier keeps a pointer word only through its own checked
carrier. Lowering refuses the comparison by naming that construct instead of
failing inside the export.

```click
import click::integer;

theorem aligned_parent_black_tag(p: void*) {
    requires aligned(p, 8);
    ensures integer::uint64_wrapping_add(address(p), 1u64) == address(p) + 1 by {
        reveal(integer::uint64_wrapping_add(address(p), 1u64));
        deduce(aligned(p, 8));
    }
}
```

```expect
fail: a complete pointer word as a UInt64 call argument is not supported yet
```
