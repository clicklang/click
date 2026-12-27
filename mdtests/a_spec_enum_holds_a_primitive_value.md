# A spec enum can hold a primitive value

Matching the outer constructor returns the original opaque value. The
payload has the same type through a generic field as it does through a
field that names the vector directly.

```click
import click::rust::vec;

spec enum Batch {
    Of(Vec<uint32>),
}

function values(b: Batch) -> Vec<uint32> {
    match b {
        Batch::Of(v) => v,
    }
}

theorem preserve(v: Vec<uint32>) {
    ensures values(Batch::Of(v)) == v by {
        reveal(values(Batch::Of(v)));
        close();
    }
}

spec enum Parcel<T> {
    Full(T),
    Empty,
}
function contents<T>(p: Parcel<T>, fallback: T) -> T {
    match p {
        Parcel::Full(value) => value,
        Parcel::Empty => fallback,
    }
}

theorem retained(v: Vec<uint32>, other: Vec<uint32>) {
    ensures contents(Parcel<Vec<uint32>>::Full(v), other) == v by {
        reveal(contents(Parcel<Vec<uint32>>::Full(v), other));
        close();
    }
}
```

```expect
pass
```
