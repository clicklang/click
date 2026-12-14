# An unavailable implication has no antecedent to prove

```click
predicate p(x: int32) { x == 0 }
predicate q(x: int32) { x == 1 }
theorem missing(x: int32) {
    ensures q(x) by {
        apply(p(x) implies q(x));
    }
}
```

```expect
fail: source implication is not an available fact
```
