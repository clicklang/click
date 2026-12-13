# An existential binder's call is not a parameter's call

`weight(x, v)` under `exists (x: Nat)` and `weight(a, v)` for the parameter
`a` name different algebraic binders, so they are different call roots:
the existential says nothing about `a`.

```click
function weight(n: Nat, v: int32) -> int32 decreases n {
    match n {
        Nat::Zero => v,
        Nat::Succ(previous) => 0,
    }
}

theorem an_existential_body_does_not_name_the_parameter(a: Nat, v: int32) {
    requires exists (x: Nat) { weight(x, v) == 7 };
    ensures weight(a, v) == 7 by {
        close();
    }
}
```

```expect
fail: could not establish `weight(a, v) == 7`
```
