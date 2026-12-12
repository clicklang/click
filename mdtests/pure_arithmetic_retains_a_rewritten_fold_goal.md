# Arithmetic retains a rewritten fold goal

The append law proves the equality used by the first rewrite. Arithmetic
must still emit a checked certificate for the resulting Integer goal.

```click
import click::integer;

function full_width_count(n: uint64) -> Integer {
    (0..n).fold(0, |acc, k| { acc + to_integer(1) })
}

theorem count_step(n: uint64) {
    requires 0u64 < n;
    requires full_width_count(n - 1u64) == to_integer(n - 1u64);
    ensures full_width_count(n) == to_integer(n) by {
        have 0u64 < n by close();
        have 1u64 <= n by deduce(0u64 < n);
        have to_integer(n - 1u64) < to_integer(n) by deduce(0u64 < n);
        have to_integer(0u64) <= to_integer(n - 1u64) by close();
        have to_integer(n - 1u64) < to_integer(18446744073709551615u64) by deduce(0u64 < n);
        apply(integer_range_fold_append(full_width_count(n - 1u64)));
        rewrite(full_width_count(n), full_width_count(n - 1u64) + 1);
        rewrite(full_width_count(n - 1u64), to_integer(n - 1u64));
        have to_integer(1u64) <= to_integer(n);
        have to_integer(n - 1u64) == to_integer(n) - to_integer(1u64);
        rewrite(to_integer(n - 1u64), to_integer(n) - to_integer(1u64));
        deduce();
    }
}
```

```expect
pass
```
