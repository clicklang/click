# The public unsigned laws work at another parameter and at concrete calls

```click
import click::integer;

theorem algebra<T: uintn>(a: T, b: T, mask: T) {
    ensures (a & b : T) == (b & a : T) by { apply(integer::and_commute(a, b)); }
    ensures ((a & b) & mask : T) == (a & (b & mask) : T) by {
        apply(integer::and_associate(a, b, mask));
    }
    ensures (a | b : T) == (b | a : T) by { apply(integer::or_commute(a, b)); }
    ensures ((a | b) & mask : T) == ((a & mask) | (b & mask) : T) by {
        apply(integer::and_or(a, b, mask));
    }
    ensures (a & 0 : T) == 0 by { apply(integer::and_zero(a)); }
    ensures (a | 0 : T) == a by { apply(integer::or_zero(a)); }
    ensures ((a ^ b) ^ b : T) == a by { apply(integer::xor_cancel(a, b)); }
    ensures to_integer((~a : T)) == integer::max<T>() - to_integer(a) by {
        apply(integer::complement_to_integer(a));
    }
}

theorem disjoint<T: uintn>(x: T, y: T) {
    requires (x & y : T) == 0;
    ensures (x | y : T) == (x + y : T) by { apply(integer::or_disjoint(x, y)); }
}

theorem tagged<T: uintn>(x: T, y: T, mask: T, sub: T) {
    requires (x & (~mask) : T) == 0;
    requires (y & mask : T) == 0;
    requires (mask & sub : T) == sub;
    ensures (x & mask : T) == x by { apply(integer::mask_keep(x, mask)); }
    ensures ((x + y) & mask : T) == x by { apply(integer::mask_add_clear(x, y, mask)); }
    ensures (y & sub : T) == 0 by { apply(integer::mask_subset(y, mask, sub)); }
    ensures (y | (x & mask) : T) == (y + (x & mask) : T) by {
        apply(integer::or_masked(y, x, mask));
    }
}

theorem counts<T: uintn>(x: T, k: T) {
    requires to_integer(k) < integer::bits<T>();
    ensures (x << 0 : T) == x by { apply(integer::shift_zero(x)); }
    ensures (x >> 0 : T) == x by { apply(integer::shift_zero(x)); }
    ensures (x << k : T) == (x * (1 << k) : T) by { apply(integer::shift_left_mul(x, k)); }
    ensures (x >> k : T) == (x / (1 << k) : T) by {
        apply(integer::shift_right_div(x, k));
    }
    ensures (x >> k : T) <= x by { apply(integer::shift_right_le(x, k)); }
}

theorem native_zero(x: uint64) {
    ensures (x << 0 : uint64) == x by { apply(integer::shift_zero(x)); }
    ensures (x >> 0 : uint64) == x by { apply(integer::shift_zero<uint64>(x)); }
}

theorem left<T: uintn>(x: T, k: T) {
    requires to_integer(k) < integer::bits<T>();
    requires to_integer(x) * to_integer((1 << k : T)) < integer::modulus<T>();
    ensures 0 < to_integer((1 << k : T));
    ensures to_integer((x << k : T)) == to_integer(x) * to_integer((1 << k : T)) by {
        apply(integer::shift_left_exact(x, k));
    }
}

theorem single_bit<T: uintn>(x: T) {
    requires 2 * to_integer(x) < integer::modulus<T>();
    ensures (x << 1 : T) == (x + x : T);
    ensures (x >> 1 : T) == (x / 2 : T);
    ensures (1 << 7 : T) == 128;
    ensures to_integer((x << 1 : T)) == 2 * to_integer(x) by {
        deduce(2 * to_integer(x) < integer::modulus<T>());
    }
}

theorem exact<T: uintn>(x: T, y: T) {
    requires to_integer(y) != 0;
    ensures to_integer((x / y : T)) == truncating_quotient(to_integer(x), to_integer(y)) by {
        apply(integer::divide_to_integer(x, y));
    }
    ensures to_integer((x % y : T)) == truncating_remainder(to_integer(x), to_integer(y)) by {
        apply(integer::remainder_to_integer(x, y));
    }
}

theorem ratio(x: uint16, y: uint16) {
    requires y != 0;
    ensures to_integer(x) == to_integer((x / y : uint16)) * to_integer(y) + to_integer((x % y : uint16)) by {
        apply(integer::quotient_remainder(x, y));
    }
}
```

```expect
pass
```
