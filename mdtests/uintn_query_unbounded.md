# A static query checks that its operand can be observed

```click
theorem invalid<T: Packable>(x: T) {
    ensures type_of(to_integer(x)) == type(Integer);
}
```

```expect
fail: Integer context cannot observe an operand of type parameter `T`
```
