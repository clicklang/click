# Proving a predicate from its revealed body

Revealing adds the equivalence for the selected application. Prove its
universal body explicitly and apply the implication back to the predicate.

```click
predicate reflexive_below(n: int32) {
    forall (i: int32) { i < n implies i == i }
}

theorem prove_reflexive_below(n: int32) {
    ensures reflexive_below(n) by {
        reveal(((reflexive_below(n))));
        have forall (i: int32) { i < n implies i == i } by {
            intro() {
                intro() {
                    close();
                }
            }
        }
        apply((forall (i: int32) { i < n implies i == i }) implies reflexive_below(n));
        close();
    }
}
```

```expect
pass
```
