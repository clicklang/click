# An enum argument must have the quantified datatype

```click
spec enum Side { Left, Right }
spec enum Other { Left, Right }

theorem wrong_enum(side: Side, other: Other) {
    requires forall (s: Side) { s == side };
    ensures Side::Left == side by {
        instantiate(forall (s: Side) { s == side }, other);
    }
}
```

```expect
fail: the argument is not a value of the universal binder's type
```
