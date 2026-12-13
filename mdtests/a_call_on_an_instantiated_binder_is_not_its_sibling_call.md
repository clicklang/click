# A call on an instantiated binder is not its sibling's call

A theorem parameter and a quantifier's binder are both algebraic binders.
A call naming either has one identity, its call root, so instantiating the
first quantifier at `a` proves `weight(a, v) + 1 == 2` and nothing about the
second quantifier's `weight(j, v)`, which is still uninstantiated: the
`3` is not established.

```click
function weight(n: Nat, v: int32) -> int32 decreases n {
    match n {
        Nat::Zero => v,
        Nat::Succ(previous) => 0,
    }
}

theorem the_first_algebraic_sibling_does_not_give_the_second(a: Nat, v: int32) {
    requires (forall (i: Nat) { weight(i, v) == 1 implies weight(i, v) + 1 == 2 }) and
        (forall (j: Nat) { weight(j, v) == 2 implies weight(j, v) == 3 });
    requires weight(a, v) == 1;
    ensures weight(a, v) == 3 by {
        instantiate(forall (i: Nat) { weight(i, v) == 1 implies weight(i, v) + 1 == 2 }, a);
        close();
    }
}
```

```expect
fail: could not establish `weight(a, v) == 3`
```
