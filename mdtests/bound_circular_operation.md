# An operation cannot call its own instance through a generic helper

```click
bound Labeled<T> { function label(x: T) -> Integer; }
function read<T: Labeled>(x: T) -> Integer { Labeled::label(x) }
function circular(x: int32) -> Integer { read(x) }
instance Labeled<int32> { function label = circular; }
```

```expect
fail: circular operation
```
