# A failed deduction after a witness explains why the premises fall short

Choosing zero leaves the goal `0 == x`. Reflexivity alone cannot prove it.

```click
theorem zero_witness(x: Integer) {
    ensures exists (z: Integer) { z == x } by {
        witness(0);
        deduce(x == x);
    }
}
```

```expect
fail: no combination of the listed premises proves it
```
