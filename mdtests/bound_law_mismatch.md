# A true theorem about the wrong operation cannot witness even an unused instance

```click
bound Stable<T> {
    function convert(x: T) -> T;
    law preserves(x: T) { ensures convert(x) == x; }
}
function always_zero(x: int32) -> int32 { 0 }
theorem unrelated(x: int32) { ensures x == x; }
instance Stable<int32> {
    function convert = always_zero;
    law preserves = unrelated;
}
```

```expect
fail: does not establish law `Stable::preserves`
```
