# Predicate unfold leaves the goal in place

A universal predicate body can be proved in a separate `have` block.
Unfolding the application alone leaves the predicate as the goal, so
`intro()` cannot enter its universal body directly.

```click
predicate reflexive_below(n: int32) {
    forall (i: int32) { i < n implies i == i }
}

theorem reflexive_below_intro(n: int32) {
    ensures reflexive_below(n) by {
        reveal(reflexive_below(n));
        intro() {}
    }
}
```

```expect
fail: `intro` requires an implication or universal goal
```
