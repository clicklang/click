# Integer defaults follow the position of a calculation

A literal sum in a binding is exact. An unconstrained sum supplied to a generic
parameter, a static type query or a package still has its promoted type.
A bare numeral can take its type from the other argument in either order.

```click
function identity<T>(value: T) -> T { value }

function first<T>(a: T, b: T) -> T { a }

theorem defaults(x: uint32, a: uint8) {
    let k = 1 + 2;
    let exact: Integer = x + 1;
    let next: uint32 = x + 1;
    ensures type_of(k) == type(Integer);
    ensures tag(pack(k)) == type_of(identity(k));
    ensures type_of(1 + 2) == type(int32);
    ensures tag(pack(1 + 2)) == type_of(identity(1 + 2));
    ensures type_of(1) == type(int32);
    ensures tag(pack(1)) == type_of(identity(1));
    ensures type_of(first(1, a)) == type(uint8);
    ensures type_of(first(a, 1)) == tag(pack(first(1, a)));
    ensures type_of(exact) == type_of(identity((x + 1 : Integer)));
    ensures type_of(next) == tag(pack((x + 1 : uint32)));
    ensures type_of(identity(next)) == type_of((x + 1 : uint32));
}

theorem scopes(a: uint8) {
    ensures type_of(let v: uint8 = a; ((v as int32) + 1 : int32))
        == tag(pack(let v: uint8 = a; ((v as int32) + 1 : int32)));
    ensures tag(pack(match Option<uint8>::Some(a) {
        Option::Some(v) => first(1, v),
        Option::None => a,
    })) == type(uint8);
    ensures type_of(match Option<uint8>::Some(a) {
        Option::Some(v) => first(v, 1),
        Option::None => a,
    }) == type(uint8);
}
```

```expect
pass
```
