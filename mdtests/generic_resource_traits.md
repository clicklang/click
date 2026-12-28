# A resource selects the price implementation for its key

The child bound `Stocked` supplies `Price` to both the item fact and
the nested ticket. Each implementation proves the same positivity law.
The two items use equally wide key types with different prices. Opening
both must expose the correct price and transfer each ticket exactly once.

```click
bound Price<T> {
    function cost(x: T) -> int32;
    law positive(x: T) { ensures cost(x) > 0; }
}

bound Stocked<T> extends Price<T> {}

function one(x: int32) -> int32 { 1 }
function two(x: uint32) -> int32 { 2 }

theorem one_positive(x: int32) {
    ensures one(x) > 0 by { reveal(one(x)); close(); }
}
theorem two_positive(x: uint32) {
    ensures two(x) > 0 by { reveal(two(x)); close(); }
}

instance Price<int32> {
    function cost = one;
    law positive = one_positive;
}
instance Price<uint32> {
    function cost = two;
    law positive = two_positive;
}
instance Stocked<int32> {}
instance Stocked<uint32> {}

abstract resource ticket<T: Price>();

resource item<K: Stocked>() {
    field key: K;
    field amount: int32;
    owns ticket<K>();
    fact amount == Price::cost<K>(key);
}

contract int32 Spend() {
    consumes ticket<int32>();
    consumes ticket<uint32>();
    ensures result == 1;
}

contract int32 Pair() {
    consumes a: item<int32>();
    consumes b: item<uint32>();
    ensures old(a.amount) == 1;
    ensures old(b.amount) == 2;
    ensures result == 1;
}

theorem sell(callback: int32 (*)()) executes callback() {
    requires Spend(callback);
    ensures Pair(callback) as { a: first, b: second } by {
        unfold(first);
        unfold(second);
        reveal(Price::cost<int32>(old(first.key)));
        reveal(Price::cost<uint32>(old(second.key)));
        step(Spend);
        close();
    }
}
```

```expect
pass
```
