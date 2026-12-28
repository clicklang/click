# Word operations keep their format and check the count at that width

```click
import click::integer;

function exclusive<T: uintn>(x: T, y: T) -> T { x ^ y }
function inverted<T: uintn>(x: T) -> T { ~x }
function quotient<T: uintn>(x: T, y: T) -> T { x / y }
function remainder<T: uintn>(x: T, y: T) -> T { x % y }

theorem width<T: uintn>(x: T, y: T) {
    let mask: T = x & y;
    ensures type_of(mask) == type(T);
    ensures type_of(x | y) == type(T);
    ensures type_of(x ^ y) == type(T);
    ensures type_of(~x) == type(T);
    ensures type_of(x << y) == type(T);
    ensures type_of(x >> y) == type(T);
    ensures type_of(x / y) == type(T);
    ensures type_of(x % y) == type(T);
    ensures tag(pack(x & y)) == type(T);
    ensures (x / 1 : T) == x;
    ensures (x % 1 : T) == 0;
    ensures (x / 0 : T) == (x / 0 : T);
    ensures (x % 0 : T) == (x % 0 : T);
}

theorem extracted<T: uintn>(x: T) {
    let inverse: T = ~x;
    let masked = x & inverse;
    ensures (x & ~x : T) == 0;
    ensures (x & inverse : T) == 0;
    ensures 0 == masked;
    ensures (x | inverse : T) == (~0 : T);
    ensures tag(pack(inverse)) == type(T);
}

theorem inferred_count(x: uint64) {
    let shifted = x << 0;
    ensures shifted == x by { apply(integer::shift_zero(x)); }
    ensures (x >> 0) == x by { apply(integer::shift_zero(x)); }
    ensures (x << 1) == (x * (1 << 1) : uint64) by {
        apply(integer::shift_left_mul(x, 1));
    }
    ensures (x >> 59i64) == (x >> 59u64);
}

theorem small() {
    let top: uint8 = 128;
    ensures (top << 1 : uint8) == 0;
    ensures (top >> 7 : uint8) == 1;
    ensures (1 << 7 : uint8) == top;
    ensures (1 << 15 : uint16) == 32768;
    ensures (65535 >> 15 : uint16) == 1;
    ensures exclusive<uint16>(65535, 5) == 65530 by {
        reveal(exclusive<uint16>(65535, 5));
        close();
    }
    ensures quotient<uint8>(255, 16) == 15 by {
        reveal(quotient<uint8>(255, 16));
        close();
    }
    ensures remainder<uint16>(65535, 256) == 255 by {
        reveal(remainder<uint16>(65535, 256));
        close();
    }
}

theorem wide() {
    let top: uint128 = 170141183460469231731687303715884105728;
    let all: uint128 = 340282366920938463463374607431768211455;
    let low: uint128 = 170141183460469231731687303715884105727;
    ensures (1 << 127 : uint128) == top;
    ensures (top >> 127 : uint128) == 1;
    ensures (top << 1 : uint128) == 0;
    ensures (all & top : uint128) == top;
    ensures (top | 1 : uint128) == (top + 1 : uint128);
    ensures (all ^ top : uint128) == (top - 1 : uint128);
    ensures inverted(all) == 0 by {
        reveal(inverted(all));
        close();
    }
    ensures (all / top : uint128) == 1;
    ensures (all % top : uint128) == (top - 1 : uint128) by {
        have (all % top : uint128) == low by close();
        have (top - 1 : uint128) == low by close();
        close();
    }
}

theorem complemented(x: uint128) {
    requires 340282366920938463463374607431768211455 == x;
    ensures type_of(~x) == type(uint128);
    ensures (~x : uint128) == 0 by {
        rewrite(x, (340282366920938463463374607431768211455 : uint128));
        close();
    }
    ensures (~(84 : uint128) : uint128) == 340282366920938463463374607431768211371;
}
```

```expect
pass
```
