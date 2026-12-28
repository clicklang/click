# Packing and recovery commute with instantiation

```click
function recover<T: Packable>(a: any, fallback: T) -> T {
    match a {
        pack<T>(value) => value,
        _ => fallback,
    }
}

function box_value<T: Packable>(x: T) -> any {
    pack(x)
}

theorem round_trip<T: Packable>(x: T, y: T) {
    ensures recover(pack(x), y) == x by {
        reveal(recover(pack(x), y));
        close();
    }
    ensures tag(box_value(x)) == type(T) by {
        reveal(box_value(x));
        close();
    }
    ensures type_of(x) == type(T);
    ensures type_of(match pack(x) {
        pack<T>(value) => value,
        _ => y,
    }) == type(T);
}

theorem concrete(x: int32, y: uint32, a: any) {
    ensures recover(pack(x), y) == y by {
        reveal(recover(pack(x), y));
        close();
    }
    ensures recover(pack(a), a) == a by {
        apply(round_trip(a, a));
        close();
    }
    ensures recover<int32>(pack(x), 0) == x by {
        apply(round_trip(x, 0));
        close();
    }
}
```

```expect
pass
```
