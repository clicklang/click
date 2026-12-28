# A constant encoding cannot reconstruct both constructors

```click
bound Codec<T> {
    function encode(x: T) -> Integer;
    function decode(n: Integer) -> T;
    law roundtrip(x: T) { ensures decode(encode(x)) == x; }
}
spec enum Bit { Zero, One }
function zero(x: Bit) -> Integer { 0 }
function always_zero(n: Integer) -> Bit { Bit::Zero }
theorem false_roundtrip(x: Bit) {
    ensures always_zero(zero(x)) == x by {
        reveal(always_zero(zero(x)));
        close();
    }
}
instance Codec<Bit> {
    function encode = zero;
    function decode = always_zero;
    law roundtrip = false_roundtrip;
}
```

```expect
fail: false_roundtrip
```
