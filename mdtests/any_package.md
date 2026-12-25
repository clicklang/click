# Tags, static types and nested packages

```click
spec enum Container { Value(any), }

function signed_or(a: any, fallback: int32) -> int32 {
    match a {
        pack<int32>(x) => x,
        _ => fallback,
    }
}

predicate same_kind(a: any, b: any) {
    tag(a) == tag(b)
}

theorem observations(x: int32, y: uint32, n: Integer, a: any) {
    ensures type_of(a) == type(any);
    ensures type_of(pack(x)) == type(any);
    ensures tag(pack(x)) == type(int32);
    ensures tag(pack(n)) == type(Integer);
    ensures tag(pack(type(int32))) == type(type);
    ensures tag(pack(pack(x))) == type(any);
    ensures tag(pack(List<uint32>::Nil)) == type(List<uint32>);
    ensures pack(x) != pack(y);
    ensures signed_or(pack(x), 0) == x by {
        reveal(signed_or(pack(x), 0));
        close();
    }
    ensures signed_or(pack(y), 1) == 1 by {
        reveal(signed_or(pack(y), 1));
        close();
    }
}

theorem congruent_packages(a: any, b: any) {
    requires a == b;
    ensures tag(a) == tag(b);
}

theorem same_payload(x: int32, y: int32) {
    requires pack(x) == pack(y);
    ensures x == y;
}

theorem floating_fields(x: float, y: double) {
    ensures tag(pack(x)) == type(float);
    ensures unpack<float>(pack(x)) == Option<float>::Some(x);
    ensures pack(x) != pack(y);
}

theorem hidden_type<T: Packable, U: Packable>(x: T, y: U) {
    requires pack(x) == pack(y);
    ensures type(T) == type(U);
}

theorem container_equality(x: int32, y: int32) {
    requires x == y;
    ensures Container::Value(pack(x)) == Container::Value(pack(y));
}

theorem queried_arms(a: any) {
    ensures type_of(match a {
        pack<Integer>(value) => pack(value),
        pack<uint32>(value) => pack(value),
        _ => pack((0 : int32)),
    }) == type(any);
    ensures type_of(match a {
        pack<int32>(i) => pack(i),
        _ => pack((0 : int32)),
    }) == type(any);
    ensures type_of(match a {
        pack<int32>(i) => i,
        _ => 0,
    }) == type(int32);
}

theorem queried_types(i: int32, u: uint32) {
    ensures type_of((-i : int32)) == type(int32);
    ensures type_of((if to_integer(i) == 0 { 1 } else { 2 } : int32)) == type(int32);
    ensures type_of(i / 0) == type(int32);
    ensures type_of(let n: int32 = i; pack(n)) == type(any);
    ensures type_of((u + 1u32 : uint32)) == type(uint32);
    ensures tag(pack((7 : Integer))) == type(Integer);
}
```

```expect
pass
```
