# A proof loop's byte range through a pointer to pointer matches the held bytes

A `loop { ... }` tactic's `views o[0][0..3]` for `uint8 **o` names three
`uint8` cells, the same range the function holds. The proof's loop clauses
are bound to their loop only when the proof reaches it, so their ranges are
typed in that loop's scope there. They used to stay untyped and be seeded
as `int32` cells, so the loop declared a range the function did not hold.

```c filename=a_proof_loop_byte_range_through_a_pointer_to_pointer_matches_the_held_bytes.c
int sum(unsigned char **o, int count) {
    int i;
    int total;
    i = 0;
    total = 0;
    while (i < count) {
        total = (*o)[2];
        i = i + 1;
    }
    return total;
}
```

```click
verifying "a_proof_loop_byte_range_through_a_pointer_to_pointer_matches_the_held_bytes.c";

int32 sum(uint8 **o, int32 count) {
    requires count >= 0;
    views o[0..1];
    views o[0][0..3];
} by {
    step();
    step();
    step();
    step();
    loop {
        views o[0..1];
        views o[0][0..3];
        invariant i >= 0 and i <= count;
        decreases count - i;
    }
    step();
}
```

```expect
pass
```
