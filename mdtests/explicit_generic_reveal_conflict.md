# A reveal must open a well typed instance

```click
function identity<T>(x: T) -> T { x }
theorem bad(x: uint32) {
    ensures x == x by {
        reveal(identity<uint64>(x));
        close();
    }
}
```

```expect
fail: type parameter `T` is both uint64 and uint32
```
