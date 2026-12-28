# An opaque field prevents packing

An outer enum inherits the packing restriction of the value it stores,
even when all the field types are concrete.

```click
import click::rust::vec;

spec enum Batch {
    Of(Vec<uint32>),
}

spec enum Shipment {
    Stored(Batch),
}

function bad(s: Shipment) -> any {
    pack(s)
}
```

```expect
fail: type `Shipment` is not Packable
```
