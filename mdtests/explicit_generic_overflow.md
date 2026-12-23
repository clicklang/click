# Selecting a signed instance preserves overflow obligations

```click
function identity<T>(v: T) -> T { v }

theorem overflow(x: int32) {
    requires x == 2147483647;
    ensures type_of(identity<int32>(x + 1)) == type(int32);
    ensures tag(pack(identity<int32>(x + 1))) == type(int32);
}
```

```expect
fail: must not overflow
```
