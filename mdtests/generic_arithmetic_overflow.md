# Packing a generic argument retains the signed overflow check

```click
function identity<T>(v: T) -> T { v }

theorem overflow(x: int32) {
    requires x == 2147483647;
    ensures type_of(identity((x + 1 : int32))) == type(int32);
    ensures tag(pack(identity((x + 1 : int32)))) == type(int32);
}
```

```expect
fail: `x + 1` must not overflow
```
