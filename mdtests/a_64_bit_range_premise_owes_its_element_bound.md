# A 64-bit range premise owes its element bound

`to_integer(n * 4u64) == 0` reads the machine product, so it holds at
`n == 2^62`. The range `p[0u64..n]` then has a byte count of zero without being
empty. A theorem that takes the range as a premise needs `n` to be a count of
elements that exist, so applying it owes `n <= 2305843009213693951u64`.

```click
import click::separation;

theorem wrapped_count_names_an_object(p: int32*, n: uint64) {
    requires to_integer(n * 4u64) == 0;
    requires 0u64 < n;
    ensures p != 0 by {
        apply(click::separation::viewable_offset_nonnull(p, 0u64, n, 0u64));
        close();
    }
}
```

```expect
fail: `n <= 2305843009213693951u64`
```
