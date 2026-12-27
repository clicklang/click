# A method must satisfy the contract of its selected instance

The implementation returns zero. The supplied proof establishes a
different property, so it cannot discharge the positivity law.

```click
bound Price<T> {
    function cost(x: T) -> int32;
    law positive(x: T) { ensures cost(x) > 0; }
}

function zero(x: int32) -> int32 { 0 }
theorem nonnegative(x: int32) {
    ensures zero(x) >= 0 by { reveal(zero(x)); close(); }
}

instance Price<int32> {
    function cost = zero;
    law positive = nonnegative;
}

abstract resource ticket<K: Price>();
contract void Use() { owns ticket<int32>(); }
```

```expect
fail: does not establish law `Price::positive`
```
