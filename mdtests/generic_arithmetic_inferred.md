# An independent argument selects each operation in either order

```click
import "explicit_generic_arithmetic_module.click";

function identity<T>(v: T) -> T { v }

function pick<A, B>(left: A, right: B, other: B, witness: Option<A>) -> A { left }

predicate same<T>(a: T, b: T) { a == b }

theorem projection<T>(a: T, b: T) {
    ensures first(a, b) == a by {
        reveal(first(a, b));
        close();
    }
}

theorem widths(a: uint8, x: uint32, n: Integer) {
    requires a == 255;
    requires x == 4294967295u32;
    let next: uint8 = a + 1;
    ensures type_of(first(1 + 2, a)) == type(uint8);
    ensures type_of(first(x, x + 1)) == type(uint32);
    ensures type_of(first(x + 1, identity(0u32))) == type(uint32);
    ensures type_of(first(x + 1, identity(n))) == type(Integer);
    ensures type_of(first(a, 1 + 2)) == type(uint8);
    ensures first(a + 1, a) == first<uint8>(next, a);
    ensures first(a, a + 1) == first<uint8>(a, next);
    ensures first(255 + 1, a) == 0u8 by {
        reveal(first<uint8>(255 + 1, a));
        close();
    }
    ensures first(x + 1, x) == 0u32 by {
        apply(projection(x + 1, x));
        close();
    }
    ensures same(x + 1, 0u32) by {
        reveal(same(x + 1, 0u32));
        close();
    }
    ensures x < first(x + 1, n) by {
        reveal(first<Integer>(x + 1, n));
        close();
    }
    ensures type_of(first(n, x + 1)) == type(Integer);
    ensures type_of(first(x + 1, n + 1)) == type(Integer);
    ensures type_of(n + x) == type(Integer);
    ensures type_of(pick(a + 1, x + 1, x, Option<uint8>::None)) == type(uint8);
    ensures pick(x + 1, x + 1, x, Option::Some(n))
        == pick<Integer, uint32>(x + 1, x + 1, x, Option::Some(n));
    ensures tag(pack(first(a * a - 1, identity(a)))) == type(uint8);
    ensures type_of(first(-a, (0 : uint8))) == type(uint8);
}

theorem scopes(a: uint8, flag: int32) {
    ensures type_of(first(if flag == 0 { a + 1 } else { 0 }, a)) == type(uint8);
    ensures type_of(first(a, if flag == 0 { 1 } else { 2 })) == type(uint8);
    ensures type_of(if flag == 0 { 1 + 2 } else { a }) == type(uint8);
    ensures tag(pack(if flag == 0 { a } else { 1 + 2 })) == type(uint8);
    ensures type_of(let v = if flag == 0 { 0 } else { a }; v) == type(uint8);
    ensures type_of(first(let v: uint8 = a; v + 1, a)) == type(uint8);
    ensures type_of(first(match Option<uint8>::Some(a) {
        Option::Some(flag) => flag + 1,
        Option::None => 0,
    }, a)) == type(uint8);
    ensures type_of(first(a + 1, let flag = a; flag)) == type(uint8);
    ensures type_of(first(flag + 1, identity<int32>(1 + 2))) == type(int32);
    ensures type_of(Option<uint8>::Some(a + 1)) == type(Option<uint8>);
    ensures type_of(first(Option::Some(a + 1), Option::Some(a))) == type(Option<uint8>);
    ensures type_of(first(1 + 2, flag as uint8)) == type(uint8);
}

theorem exact(a: uint8, n: Integer, p: int32*, q: int32*, i: int32) {
    ensures type_of(first(match Option<uint8>::Some(a) {
        Option::None => 0,
        Option::Some(n) => n + 1,
    }, n)) == type(Integer);
    ensures type_of(first(((p + (i + 1)) - q) + 1, n)) == type(Integer);
    ensures type_of(first<Integer>((p - q) + 1, n)) == type(Integer);
    ensures type_of(address(p) + 1) == type(uint64);
    ensures type_of(first(1 + 2, identity(0u8))) == type(uint8);
    ensures type_of((p + (i + 1)) - q) == type(int64);
    ensures type_of(first((i / i) + 1, n)) == type(Integer);
}

theorem extracted(x: uint32, n: Integer) {
    let word = x;
    let zero = 0u32;
    let next = first(x + 1, identity(zero));
    let sum = identity(n) + x;
    ensures type_of(word) == type(uint32);
    ensures type_of(next) == type_of(first(word + 1, zero));
    ensures tag(pack(next)) == type(uint32);
    ensures type_of(sum) == type(Integer);
    ensures type_of(first(x + 1, sum)) == type(Integer);
}
```

```expect
pass
```
