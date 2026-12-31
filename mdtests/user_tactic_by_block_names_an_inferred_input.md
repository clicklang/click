# A tactic's `by` block names an inferred input

The map of `touch()` leaves out `item`, so Click selects the one held
`Counter`. The requirement proved in the `by` block reads that instance,
`local.revision == 7`, exactly as when the map names it.

```c filename=user_tactic_by_block.c
void caller(void) {}
```

```click
verifying "user_tactic_by_block.c";

resource Counter() { field revision: int32; }

tactic touch() {
    owns item: Counter();
    requires item.revision == 7;
    ensures item.revision == 7;
} by {
    have item.revision == 7;
}

void caller() {
    owns local: Counter();
    requires local.revision == 7;
    ensures local.revision == 7;
} by {
    touch() by { close(); }
    touch({ item: local }) by { close(); }
    step_until(function.exit);
}
```

```expect
pass
```
