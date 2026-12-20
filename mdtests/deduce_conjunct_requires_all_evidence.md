# Inferring a theorem argument does not supply a missing conjunct

The caller has both facts but cites only the bound. Discovering `limit`
through that bound must leave the other requirement unsatisfied.

```click
predicate bounded_by(x: int32, limit: int32) { x <= limit and limit <= 10 }
predicate in_range(x: int32) { 0 <= x and x <= 10 }

theorem range_from_bound(x: int32, limit: int32) {
    requires 0 <= x and bounded_by(x, limit);
    ensures in_range(x) by {
        reveal(bounded_by(x, limit));
        reveal(in_range(x));
        have x <= 10 by { deduce(x <= limit, limit <= 10); }
        close();
    }
}

theorem missing(a: int32, b: int32) {
    requires bounded_by(a, b);
    requires 0 <= a;
    ensures in_range(a) by {
        have h: bounded_by(a, b);
        deduce(h);
    }
}
```

```expect
fail: `deduce` could not prove the current goal from only its listed premises
```
