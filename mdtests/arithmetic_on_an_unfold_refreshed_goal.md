# Arithmetic reads the goal after an explicit fold-law rewrite

The append law establishes an equality over the named function. The
`rewrite` substitutes that equality in the goal before `deduce` reads its
Integer arithmetic.

```click
function total(lo: int32, hi: int32) -> Integer {
    (lo..hi).fold(0, |acc, k| { acc + to_integer(k) })
}

theorem refreshed_goal(lo: int32, hi: int32) {
    requires 0 <= lo;
    requires lo < hi;
    requires hi < 2147483647;
    requires defined(hi - 1);
    requires to_integer(lo) <= to_integer(hi - 1);
    ensures total(lo, hi) == total(lo, hi - 1) + to_integer(hi - 1) by {
        have to_integer(hi - 1) < 2147483647 by {
            deduce(0 <= lo, lo < hi, hi < 2147483647);
        }
        have total(lo, hi) == total(lo, hi - 1) + to_integer(hi - 1);
        rewrite(total(lo, hi), total(lo, hi - 1) + to_integer(hi - 1));
        deduce(to_integer(lo) <= to_integer(hi - 1));
    }
}
```

```expect
pass
```
