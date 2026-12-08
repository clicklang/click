# Predicate unfolding retains the declared range type

Both supplied bounds are `uint32` variables. The predicate declares them
as `uint64`, so its unfolded range must keep that type for its witness.

```c filename=widened.c
int32 widened_range(uint8 p[], uint32 lo, uint32 hi) { return 0; }
```
```click
import click::bytes;
verifying "widened.c";
int32 widened_range(uint8 p[], uint32 lo, uint32 hi) {
    requires viewable(p[0..hi as uint64]);
    requires bytes::contains(p, lo, hi, 'x');
    ensures bytes::contains(p, lo, hi, 'x') by {
        step_until(function.exit);
        reveal(bytes::contains(p, lo, hi, 'x'));
        let found = obtain(exists (found: uint64) {
            lo as uint64 <= found and found < hi as uint64 and p[found] == 'x'
        });
        have ((lo as uint64)..(hi as uint64)).any(|k| { p[k] == 'x' }) by {
            witness(found);
            close();
        }
        close();
    }
}
```

```expect
pass
```
