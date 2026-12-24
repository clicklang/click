# A theorem applied at an earlier state reads an unpacked pointer there

The pointer comes out of a datatype value, so its name carries no state of its
own.

```c filename=a_theorem_applied_at_entry_unpacks_no_current_pointer.c
void w(int *p) { p[0] = 1; }
```

```click
verifying "a_theorem_applied_at_entry_unpacks_no_current_pointer.c";

spec enum Slot { Empty, Full(int32*) }

theorem same(q: int32*) {
    ensures (match Slot::Full(q) { Slot::Empty => 0, Slot::Full(r) => r[0] }) == q[0]
        by { close(); }
}

void w(int32* p) {
    owns p[0..1];
    requires p[0] == 7;
    ensures 0 == 1;
} by {
    step_until(function.exit);
    apply(same(old(p)));
    close();
}
```

```expect
fail: `ensures 0 == 1` failed
```
