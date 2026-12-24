# Inferred signed operands cannot instantiate an unsigned parameter

```click
function identity<T: uintn>(x: T) -> T { x }
theorem signed(x: int32) {
    ensures type_of(identity(x)) == type(int32);
}
```

```expect
fail: does not satisfy `uintn`
```
