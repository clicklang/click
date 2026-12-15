# A structural induction application leaves a known goal open

The induction instance concerns the tail. The preceding fact about the
whole chain must not cause the application to discharge the goal.

```click
spec enum Chain { Nil, Link(Chain) }

theorem identity(xs: Chain) {
    ensures xs == xs by {
        let ih = induct(xs);
        match xs {
            Chain::Nil => { close(); }
            Chain::Link(tail) => {
                have xs == xs;
                apply(ih(tail));
                close();
            }
        }
    }
}
```

```expect
pass
```
