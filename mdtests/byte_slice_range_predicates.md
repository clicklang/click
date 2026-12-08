# byte-slice range predicates

This checks byte-slice predicates that are useful before committing to a full
C-string abstraction. `bytes::contains` is existential for symbolic ranges, so
proof scripts can open it with `let ... = obtain(...)` after unfolding. `bytes::all_not_equal`
is universal and can be used as a finite range fact after unfolding. A byte
range is measured as C measures it, in `size_t`, so the C `int32` length `n`
is converted where it is passed: `n as uint64`.

```c filename=byte_slice_range_predicates.c
int32 byte_slice_range_predicates(uint8 p[], int32 n) {
    return 0;
}
```

```click
import click::bytes;

verifying "byte_slice_range_predicates.c";

int32 byte_slice_range_predicates(uint8 p[], int32 n) {
    requires viewable(p[0..n]);
    requires viewable(p[0..3]);
    requires bytes::contains(p, 0, n as uint64, 'x');
    requires bytes::all_not_equal(p, 0, 3, 'y');

    ensures opened_contains: bytes::contains(p, 0, n as uint64, 'x') by {
        step_until(function.exit);
        reveal(bytes::contains(p, 0, n as uint64, 'x'));
        let found = obtain(exists (found: uint64) {
            0u64 <= found and found < n as uint64 and p[found] == 'x'
        });
        have (0u64..n as uint64).any(|k| { p[k] == 'x' }) by {
            witness(found);
            close();
        }
        close();
    }

    ensures second_prefix_byte_is_not_y: p[1] != 'y' by {
        step_until(function.exit);
        reveal(bytes::all_not_equal(p, 0, 3, 'y'));
        close();
    }
}
```

```expect
pass
```
