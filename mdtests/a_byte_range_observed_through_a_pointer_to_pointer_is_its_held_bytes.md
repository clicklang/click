# A byte range observed through a pointer to pointer is its held bytes

`observe(o[0][0..3])` in a proof, for `uint8 **o`, observes the three
`uint8` cells the function holds. A proof script's resource clause is
elaborated where the proof states it, as a `have` goal there is. It used to
stay untyped and be seeded as `int32` cells, twelve bytes the function did
not hold, so the observation was refused.

```c filename=a_byte_range_observed_through_a_pointer_to_pointer_is_its_held_bytes.c
int first(unsigned char **o) {
    return (*o)[0];
}
```

```click
verifying "a_byte_range_observed_through_a_pointer_to_pointer_is_its_held_bytes.c";

int32 first(uint8 **o) {
    views o[0..1];
    views o[0][0..3];
} by {
    have viewable(o[0][0..3]) by { observe(o[0][0..3]); }
    step_until(function.exit);
}
```

```expect
pass
```
