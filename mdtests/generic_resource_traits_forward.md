# A nested resource needs evidence at its own binder

The wrapper is missing the price requirement. Even a single concrete
caller with a valid price implementation cannot supply it for every key.

```click
bound Price<T> { function cost(x: T) -> int32; }
function one(x: int32) -> int32 { 1 }
instance Price<int32> { function cost = one; }

abstract resource ticket<K: Price>();
resource wrapper<T>() { owns ticket<T>(); }
contract void Use() { owns wrapper<int32>(); }
```

```expect
fail: requires the bound `T: Price`
```
