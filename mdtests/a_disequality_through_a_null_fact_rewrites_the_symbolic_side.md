# A disequality through a null fact rewrites the symbolic side

The smart search does not rewrite the null pointer in `p != 0` into `q` under
`q == 0`: the written `0` of that step does not lower back to the null the
goal holds, so the step would not replay (a pointer round-trip gap). The
route assumes the negation and rewrites the symbolic side instead.

```click
theorem a_disequality_through_a_null_fact(p: int32*, q: int32*) {
    requires q == 0;
    requires p != q;
    ensures p != 0 by {
        have (p == 0) implies (p == q) by {
            intro() {
                rewrite(q, 0);
                close();
            }
        }
        close();
    }
}
```

```expect
pass
```
