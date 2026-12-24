# Generic unsigned laws are reusable in both directions

```click
import click::integer;

theorem use_ring<T: uintn>(base: T, a: T, b: T) {
    requires a != b;
    ensures (base + a - a : T) == base by {
        apply(integer::add_sub_cancel(base, a));
    }
    ensures (base + a : T) != (base + b : T) by {
        apply(integer::add_distinct<T>(base, a, b));
    }
    ensures integer::wrapping_sub(integer::wrapping_add(a, b), b) == a by {
        reveal(integer::wrapping_sub(integer::wrapping_add(a, b), b));
        reveal(integer::wrapping_add(a, b));
        apply(integer::add_sub_cancel(a, b));
        close();
    }
}

theorem distance<T: uintn>(x: T, limit: T) {
    requires x < limit;
    ensures to_integer(((0 - x) + (limit - 1) : T)) < to_integer(((0 - x) + limit : T)) by {
        apply(integer::difference_decreases_after_increment(x, limit));
    }
}

theorem inferred(x: uint32) {
    ensures integer::wrapping_add(x, 1) == integer::wrapping_add<uint32>(x, 1);
    ensures integer::wrapping_add(1, x) == (1 + x : uint32) by {
        reveal(integer::wrapping_add(1, x));
        close();
    }
    ensures integer::wrapping_mul(x + 1, x) == ((x + 1) * x : uint32) by {
        reveal(integer::wrapping_mul(x + 1, x));
        close();
    }
}

theorem explicit() {
    ensures integer::wrapping_add<uint8>(255, 1) == 0 by {
        reveal(integer::wrapping_add<uint8>(255, 1));
        close();
    }
    ensures integer::wrapping_sub<uint16>(0, 1) == 65535 by {
        reveal(integer::wrapping_sub<uint16>(0, 1));
        close();
    }
    ensures integer::wrapping_mul<uint128>(170141183460469231731687303715884105728, 2) == 0 by {
        reveal(integer::wrapping_mul<uint128>(170141183460469231731687303715884105728, 2));
        close();
    }
}

theorem increment(x: uint64) {
    requires to_integer(x) < integer::max<uint64>();
    ensures (x + 1 : uint64) > x by {
        apply(integer::increment_gt(x));
    }
}

theorem no_carry(x: uint32, y: uint32) {
    requires to_integer(x) + to_integer(y) < integer::modulus<uint32>();
    ensures to_integer((x + y : uint32)) == to_integer(x) + to_integer(y) by {
        apply(integer::add_to_integer(x, y));
    }
}

theorem carry(x: uint8, y: uint8) {
    requires integer::modulus<uint8>() <= to_integer(x) + to_integer(y);
    ensures (x + y : uint8) < x by {
        apply(integer::add_with_carry(x, y));
    }
}

theorem difference(x: uint128, y: uint128) {
    requires y <= x;
    ensures to_integer((x - y : uint128)) == to_integer(x) - to_integer(y) by {
        apply(integer::subtract_to_integer(x, y));
    }
}

theorem borrow<T: uintn>(x: T, y: T) {
    requires x < y;
    ensures (x - y : T) > x by {
        apply(integer::subtract_with_borrow(x, y));
    }
}

theorem product<T: uintn>(x: T, y: T) {
    requires to_integer(x) * to_integer(y) < integer::modulus<T>();
    ensures to_integer((x * y : T)) == to_integer(x) * to_integer(y) by {
        apply(integer::multiply_to_integer(x, y));
    }
}

theorem detect(x: uint16, y: uint16) {
    requires (x + y : uint16) < x;
    ensures 65536 <= to_integer(x) + to_integer(y) by {
        apply(integer::carry_of_add_lt(x, y));
    }
}
```

```expect
pass
```
