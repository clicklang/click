# Preserve promoted operations and observations with written domains

An exact comparison observes a machine call after its argument has been
evaluated. The comparison cannot change how the call was instantiated.

```click
function identity<T>(value: T) -> T { value }

function first<T>(a: T, b: T) -> T { a }

theorem numerals(x: uint32, a: uint8, z: int32, n: Integer) {
    ensures type_of(first(-(a as int32), z)) == type(int32);
    ensures type_of(identity<int32>(z + 1)) == type(int32);
    ensures type_of(first(x, 1)) == type(uint32);
    ensures type_of(first(1, x)) == type(uint32);
    ensures type_of(first<int32>(1, 2)) == type(int32);
    ensures type_of(first(1, n)) == type(Integer);
    ensures type_of(first(18446744073709551616, n)) == type(Integer);
    ensures type_of(identity<int32>(-2147483648)) == type(int32);
    ensures type_of(identity(-9223372036854775808i64)) == type(int64);
    ensures type_of(identity<uint64>(1u64 + (x as uint64))) == type(uint64);
    ensures first(255, a) == 255 by {
        reveal(first(255, a));
        close();
    }
}

theorem reflexive<T>(v: T) {
    ensures v == v;
}

theorem observations(x: uint32, y: uint32, a: uint8, n: Integer) {
    ensures type_of(identity<uint32>(x + 1)) == type(uint32) by {
        apply(reflexive<uint32>(x + 1));
        apply(reflexive((x + 1 : Integer)));
        close();
    }
    ensures type_of(identity(Option::Some((x + 1 : uint32)))) == type(Option<uint32>);
    ensures type_of(identity<uint32>(1 + x)) == tag(pack((1 + x : uint32)));
    ensures type_of(identity<uint32>(x * y - 1)) == type_of((x * y - 1 : uint32));
    ensures type_of(identity<int32>(-(a as int32))) == type(int32);
    ensures type_of(identity<int32>((a as int32) + (a as int32))) == type(int32);
    ensures type_of(identity<int32>(1 + 2)) == type(int32);
    ensures type_of(identity<uint32>(if x == y { x + 1 } else { y })) == type(uint32);
    ensures type_of(identity(if x == y { (x + 1 : Integer) } else { 0 })) == type(Integer);
    ensures type_of((identity(x) + 1 : uint32)) == type(uint32);
    ensures tag(pack(identity<uint32>(x + 1))) == type(uint32);
    ensures tag(pack(to_integer(x))) == type(Integer);
    ensures type_of(identity(n + 1)) == type(Integer);
    ensures identity(n + 1) == n + 1 by {
        reveal(identity(n + 1));
        close();
    }
    ensures type_of(identity((x + y : Integer))) == type(Integer);
    ensures type_of(identity(to_integer(x + y))) == type(Integer);
}

theorem promoted_byte(a: uint8, z: int32) {
    requires a == 255;
    ensures type_of(let w: uint8 = a; ((w as int32) + 1 : int32)) == type(int32);
    ensures type_of(identity(let w: uint8 = a; ((w as int32) + 1 : int32))) == type(int32);
    ensures type_of(identity(match Option<uint8>::Some(a) {
        Option::Some(v) => ((v as int32) + 1 : int32),
        Option::None => z,
    })) == type(int32);
    ensures identity(let w: uint8 = a; ((w as int32) + 1 : int32)) == 256 by {
        reveal(identity(let w: uint8 = a; ((w as int32) + 1 : int32)));
        close();
    }
}

theorem boundary(x: uint32) {
    requires x == 4294967295u32;
    ensures identity<uint32>(x + 1) == 0u32 by {
        reveal(identity<uint32>(x + 1));
        close();
    }
    ensures x < identity((x + 1 : Integer)) by {
        reveal(identity((x + 1 : Integer)));
        close();
    }
    ensures 4294967296 == identity((x + 1 : Integer)) by {
        reveal(identity((x + 1 : Integer)));
        close();
    }
}
```

```expect
pass
```
