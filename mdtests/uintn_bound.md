# An unsigned parameter retains its type and satisfies Packable

```click
function identity<T: uintn>(x: T) -> T { x }
function store<T: Packable>(x: T) -> any { pack(x) }
predicate same<T: uintn>(x: T, y: T) { x == y }

theorem boxed<U: uintn>(x: U) {
    ensures type_of(identity(x)) == type(U);
    ensures same<U>(identity<U>(x), x) by {
        reveal(same<U>(identity<U>(x), x));
        reveal(identity<U>(x));
        close();
    }
    ensures tag(store(x)) == type(U) by {
        reveal(store(x));
        close();
    }
}

theorem forwarded<T: uintn>(x: T) {
    ensures tag(store(x)) == type(T) by {
        apply(boxed(x));
        close();
    }
}

theorem instances(a: uint8, b: uint16, c: uint32, d: uint64, e: uint128) {
    ensures type_of(identity(a)) == type(uint8);
    ensures type_of(identity(b)) == type(uint16);
    ensures type_of(identity(c)) == type(uint32);
    ensures type_of(identity(d)) == type(uint64);
    ensures type_of(identity(e)) == type(uint128);
    ensures identity<uint8>(a) == identity(a);
    ensures tag(store(c)) == type(uint32) by {
        apply(forwarded<uint32>(c));
        close();
    }
}
```

```expect
pass
```
