# Every component of a compound bound needs evidence

```click
bound Labeled<T> {}
bound Indexed<T> {}
instance Labeled<uint32> {}

function key<T: Labeled + Indexed>(value: T) -> T { value }
function invalid(value: uint32) -> uint32 { key(value) }
```

```expect
fail: no instance of `Indexed`
```
