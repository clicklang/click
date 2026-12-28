# Unconstrained numerals and sums have one exact default

An inferred binding, a generic call, a static query and a package agree on
the type of a literal calculation. Explicit types preserve the machine
instances and payloads that these calls used before the change.

```click
function identity<T>(value: T) -> T { value }

function first<T>(a: T, b: T) -> T { a }

function with_option<T>(value: T, other: Option<T>) -> T { value }

theorem defaults(x: uint32, a: uint8) {
    let one = 1;
    let k = 1 + 2;
    let exact: Integer = x + 1;
    let next: uint32 = x + 1;
    ensures type_of(one) == type(Integer);
    ensures type_of(1) == type_of(one);
    ensures type_of(identity(1)) == tag(pack(one));
    ensures tag(pack(1)) == type(Integer);
    ensures type_of(k) == type(Integer);
    ensures type_of(1 + 2) == type_of(k);
    ensures type_of(identity(1 + 2)) == tag(pack(k));
    ensures tag(pack(1 + 2)) == type(Integer);
    ensures type_of(first(1, 2)) == type(Integer);
    ensures type_of(with_option(1, Option::None)) == type(Integer);
    ensures type_of(with_option(1 + 2, Option::None)) == type(Integer);
    ensures type_of(with_option(1, Option::Some(a))) == type(uint8);
    ensures type_of(first(1 + 2, 3)) == type(Integer);
    ensures type_of(first(1, 2 * 3 - 4)) == type(Integer);
    ensures type_of(first(x + 1, identity(1))) == type(Integer);
    ensures type_of((1 + 2 : int32)) == type(int32);
    ensures tag(pack((1 + 2 : int32))) == type_of(identity<int32>(1 + 2));
    ensures type_of((1 : int32)) == type(int32);
    ensures tag(pack((1 : int32))) == type_of(identity<int32>(1));
    ensures type_of(first(1, a)) == type(uint8);
    ensures type_of(first(a, 1)) == tag(pack(first(1, a)));
    ensures type_of(exact) == type_of(identity((x + 1 : Integer)));
    ensures type_of(next) == tag(pack((x + 1 : uint32)));
    ensures type_of(identity(next)) == type_of((x + 1 : uint32));
}

theorem scopes(a: uint8) {
    let start = old(1);
    let entry = at(function.entry, 1 + 2);
    let nested = let t = 1; t + 2;
    ensures type_of(start) == type_of(old(1));
    ensures type_of(entry) == type_of(at(function.entry, 1 + 2));
    ensures type_of(nested) == type(Integer);
    ensures type_of(old(1)) == type(Integer);
    ensures type_of(at(function.entry, 1 + 2)) == type(Integer);
    ensures type_of(if a == 0 { -1 } else { 1 + 2 }) == type(Integer);
    ensures tag(pack(let t = 1; t + 2)) == type(Integer);
    ensures type_of(first(match Option<uint8>::Some(a) {
        Option::Some(v) => 1,
        Option::None => 2 + 3,
    }, 4)) == type(Integer);
    ensures type_of(identity(if a == 0 { 1 } else { a })) == type(uint8);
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
