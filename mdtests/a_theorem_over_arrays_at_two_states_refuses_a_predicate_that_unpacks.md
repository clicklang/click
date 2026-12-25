# A theorem over arrays at two states refuses a predicate over a packed pointer

The predicate reads through the pointer it unpacks, which carries no state.

```c filename=a_theorem_over_arrays_at_two_states_refuses_a_predicate_that_unpacks.c
void w(int *p) { p[0] = 1; }
```

```click
verifying "a_theorem_over_arrays_at_two_states_refuses_a_predicate_that_unpacks.c";

spec enum Slot { Empty, Full(int32*) }

predicate holds(s: Slot, x: int32) {
    (match s { Slot::Empty => 0, Slot::Full(r) => r[0] }) == x
}

theorem same(q: int32*, r: int32*) {
    ensures holds(Slot::Full(q), q[0]) by { reveal(holds(Slot::Full(q), q[0])); close(); }
}

void w(int32* p) {
    owns p[0..1];
    requires p[0] == 7;
    ensures 0 == 1;
} by {
    step_until(function.exit);
    apply(same(old(p), p));
    close();
}
```

```expect
fail: the arguments of theorem `same` name arrays at different states
```
