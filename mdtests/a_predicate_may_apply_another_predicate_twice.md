# A predicate may apply another predicate twice

Predicate bodies must be acyclic, but two of them may share a predicate, in
any order of declaration and through a callback argument. This is the
accepted counterpart of `predicates_may_not_apply_each_other_in_a_cycle.md`.

```click
function holds_at(property: fn(int32) -> Prop, x: int32) -> Prop { property(x) }

predicate denied(x: int32) { not relayed(x) and not is_one(x) }
predicate relayed(x: int32) { holds_at(|y: int32| -> Prop { is_one(y) }, x) }
predicate is_one(x: int32) { x == 1 }

theorem zero_is_denied() {
    ensures denied(0) by {
        reveal(denied(0));
        reveal(relayed(0));
        reveal(is_one(0));
        close();
    }
}
```

```expect
pass
```
