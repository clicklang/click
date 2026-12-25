# A pointer at a constant distance reaches the owner's elements but not past its end

`p` is `z + 10` and the caller owns 20 elements of `z`, so `p[10]` is `z[20]`,
one past the last.

```c filename=a_pointer_at_a_constant_distance_reaches_the_owners_elements_rejects_past_the_end.c
void write(int32 *p, int32 *z) {
    p[10] = 7;
}
```

```click
verifying "a_pointer_at_a_constant_distance_reaches_the_owners_elements_rejects_past_the_end.c";

void write(int32 *p, int32 *z) {
    requires p == z + 10;
    owns z[0..20];
}
```

```expect
fail: owns p[10]
```
