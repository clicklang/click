# A static query must check its operand

```click
function identity(i: int32) -> int32 { i }
theorem wrong() {
    ensures type_of(identity(List<uint32>::Nil)) == type(int32);
}
```

```expect
fail: expects int32, got List<uint32>
```
