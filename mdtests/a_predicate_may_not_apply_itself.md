# A predicate may not apply itself

`reveal` equates a predicate application with the predicate's body. The body
of `p` below denies its own application, so no proposition satisfies that
equivalence, and assuming it would prove `0 == 1`. A predicate has no measure
to make a recursive body well founded, so the declaration is refused.

```click
predicate p(x: int32) { not p(x) }

theorem absurd() {
    ensures 0 == 1 by {
        reveal(p(0));
        close();
    }
}
```

```expect
fail: recursive predicate `p`: p -> p
```
