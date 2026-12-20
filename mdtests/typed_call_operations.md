# Mixed call arguments retain their own types

An equality can replace an argument of a Boolean predicate. Both an
explicit rewrite and a binder rename leave the other argument, an
`int32` conditional, intact.

```click checked-only
function hit(x: int32) -> Bool { x == 17 }
function observe(x: int32, v: int32) -> Bool { x == v }

theorem transport(a: int32, b: int32) {
    requires a == b;
    requires hit(b);
    ensures hit(a) by { rewrite(a, b); close(); }
}

theorem transport_choice(a: int32, b: int32, c: Bool) {
    requires a == b;
    requires observe(b, if c { 1 } else { 2 });
    ensures observe(a, if c { 1 } else { 2 }) by { rewrite(a, b); close(); }
}

theorem rename(c: Bool) {
    requires forall (a: int32) { observe(a, if c { 1 } else { 2 }) == true };
    ensures forall (b: int32) { observe(b, if c { 1 } else { 2 }) == true } by { close(); }
}
termination by { check_termination_callbacks(); close(); }
```

```expect
pass
```
