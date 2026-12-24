# An implicit introduction hides an outer datatype parameter

Inside the block, `x` is the quantified byte. Only `outer.x` has the
parameter's type, as checked in `generic_arithmetic_binders.md`.

```click
theorem wrong_type(x: Option<int32>) {
    ensures forall (x: uint8) { x == x } by {
        intro() {
            have type_of(x) == type(Option<int32>);
            close();
        }
    }
}
```

```expect
fail: goal: type(uint8) == type(Option<int32>)
```
