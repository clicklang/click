# A fold over a symbolic range is nonnegative by induction

Each arm states the equation it needs with `have`. The step uses
`rewrite` to expose the shorter call from the induction hypothesis.
The last index retains the native int32 comparison of the step body.

```click
import click::integer;

function marks(lo: int32, hi: int32) -> Integer {
    (lo..hi).fold(0, |acc, k| { acc + to_integer(if k == 0 { 1 } else { 0 }) })
}

theorem marks_nonnegative(lo: int32, hi: int32) {
    requires 0 <= lo;
    requires 0 <= hi;
    ensures 0 <= marks(lo, hi) by {
        let ih = induct(hi);
        if hi <= lo {
            have marks(lo, hi) == 0;
            close();
        } else {
            have lo < hi;
            have 0 <= to_integer(hi - 1) by { deduce(0 <= lo, lo < hi); }
            have to_integer(hi - 1) < to_integer(hi) by { deduce(0 <= lo, lo < hi); }
            apply(ih(hi - 1));
            have to_integer(lo) <= to_integer(hi - 1) by { deduce(0 <= lo, lo < hi); }
            have to_integer(hi - 1) < 2147483647 by { deduce(0 <= lo, lo < hi); }
            have marks(lo, hi) == marks(lo, hi - 1) + to_integer(if (hi - 1) as int32 == 0 { 1 } else { 0 });
            rewrite(marks(lo, hi), marks(lo, hi - 1) + to_integer(if (hi - 1) as int32 == 0 { 1 } else { 0 }));
            have 0 <= to_integer(if (hi - 1) as int32 == 0 { 1 } else { 0 });
            deduce(
                0 <= marks(lo, hi - 1),
                0 <= to_integer(if (hi - 1) as int32 == 0 { 1 } else { 0 })
            );
        }
    }
}
```

```expect
pass
```
