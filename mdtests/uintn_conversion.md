# Unsigned metadata and conversions retain their type argument

```click
import click::integer;

// This is ordinary user code even though the function has the same leaf name.
function bits<T: uintn>() -> Integer { (7 : Integer) }

theorem at_all_widths() {
    ensures bits<uint64>() == 7 by {
        reveal(bits<uint64>());
        close();
    }
    ensures type_of(integer::from_integer<uint8>(-1)) == type(uint8);
    ensures integer::bits<uint8>() == 8;
    ensures integer::modulus<uint16>() == 65536;
    ensures integer::max<uint32>() == 4294967295;
    ensures integer::bits<uint64>() == 64;
    ensures integer::modulus<uint128>() == 340282366920938463463374607431768211456;
    ensures integer::max<uint128>() == 340282366920938463463374607431768211455;
    ensures integer::from_integer<uint16>(256) == 256;
    ensures integer::wrapping_from<uint8>(-513) == 255;
    ensures integer::wrapping_from<uint8>(512) == 0;
    ensures integer::wrapping_from<uint16>(integer::modulus<uint16>() + 1) == 1;
    ensures to_integer(integer::wrapping_from<uint128>(0 - 1)) == integer::max<uint128>();
    ensures integer::from_integer<uint8>(0 + 1) == 1;
    ensures to_integer(integer::wrapping_from<uint128>(-1)) == 340282366920938463463374607431768211455;
}

theorem total(n: Integer) {
    ensures integer::wrapping_from<uint8>(n) == integer::wrapping_from<uint8>(n);
    ensures integer::wrapping_from<uint128>(n) == integer::wrapping_from<uint128>(n);
}

theorem round_trip<T: uintn>(x: T) {
    ensures type_of(integer::from_integer<T>(integer::modulus<T>())) == type(T);
    ensures integer::from_integer<T>(to_integer(x)) == x;
    ensures integer::wrapping_from<T>(to_integer(x)) == x;
    ensures integer::wrapping_from<T>(to_integer(x) + integer::modulus<T>()) == x;
    ensures to_integer(integer::wrapping_from<T>(-1)) == integer::max<T>();
    ensures to_integer(integer::wrapping_from<T>(integer::modulus<T>())) == 0;
}

theorem periodic<T: uintn>(n: Integer) {
    ensures integer::wrapping_from<T>(n + integer::modulus<T>()) == integer::wrapping_from<T>(n);
}

theorem inclusive<T: uintn>(n: Integer) {
    requires 0 <= n;
    requires n <= integer::max<T>();
    ensures to_integer(integer::from_integer<T>(n)) == n by {
        deduce(0 <= n, n <= integer::max<T>());
    }
}

theorem exact<T: uintn>(n: Integer) {
    requires 0 <= n;
    requires n < integer::modulus<T>();
    ensures to_integer(integer::from_integer<T>(n)) == n by {
        deduce(0 <= n, n < integer::modulus<T>());
    }
}
```

```expect
pass
```
