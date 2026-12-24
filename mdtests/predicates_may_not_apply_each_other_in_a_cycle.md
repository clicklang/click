# Predicates may not apply each other in a cycle

The cycle here passes through a second predicate and through a callback
argument. Revealing both would equate `denied(0)` with its own negation.

```click
function holds_at(property: fn(int32) -> Prop, x: int32) -> Prop { property(x) }

predicate denied(x: int32) { not relayed(x) }
predicate relayed(x: int32) { holds_at(|y: int32| -> Prop { denied(y) }, x) }

theorem absurd() {
    ensures 0 == 1 by {
        reveal(denied(0));
        reveal(relayed(0));
        if denied(0) { close(); } else { close(); }
    }
}
```

```expect
fail: recursive predicate `denied`: denied -> relayed -> denied
```
