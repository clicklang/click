# Unsuffixed numerals do not choose an unsigned format

```click
function identity<T: uintn>(x: T) -> T { x }
theorem unspecified() {
    ensures type_of(identity(1)) == type(Integer);
}
```

```expect
fail: write the type argument explicitly
```
