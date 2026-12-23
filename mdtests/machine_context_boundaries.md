# Context stops at calls, conversions and nested annotations

```click
function pass<T>(v: T) -> T { v }
function byte(n: uint8) -> uint8 { n }

theorem boundaries(a: uint8, b: uint8, x: uint32) {
    requires a == 255u8;
    requires b == 1u8;
    requires x == 4294967295u32;
    let negated: uint8 = -b;
    let promoted: int32 = (a as int32) + (b as int32);
    let next: uint32 = x + 4294967295;
    ensures negated == (-b : uint8);
    ensures promoted == 256;
    ensures next == (x + 4294967295 : uint32);
    ensures type_of((x : Integer)) == type(Integer);
    ensures (x : Integer) == 4294967295;
    ensures (a + b : uint8) + 1 == 1 by {
        have (a + b : uint8) == 0u8 by {
            rewrite(a, 255u8);
            rewrite(b, 1u8);
            close();
        }
        have to_integer((a + b : uint8)) == 0 by {
            rewrite((a + b : uint8), 0u8);
            close();
        }
        rewrite(to_integer((a + b : uint8)), (0 : Integer));
        close();
    }
    ensures (a + b : Integer) + 1 == 257;
    ensures to_integer(a + b) == 256;
    ensures (-b : uint8) == 255;
    ensures ((a + b : uint8) : Integer) == 0;
    ensures ((x + 1 : uint32) + 1 : Integer) == 1;
    ensures ((a + b : uint8) as uint32 + x : uint32) == x;
    ensures (pass(x) + 1 : uint32) == 0 by {
        reveal(pass(x));
        close();
    }
    ensures type_of(pass((a + b : uint8))) == type(uint8);
    ensures type_of(Option::Some((a + b : uint8))) == type(Option<uint8>);
    ensures ((x << 1) + 1 : uint32) == x;
    ensures type_of(((x >> 1u64) + 1 : uint32)) == type(uint32);
    ensures (byte(a) + b : uint8) == 0 by {
        reveal(byte(a));
        close();
    }
    ensures (let z: uint8 = b; a + z : uint8) == 0;
    ensures (match Option<uint8>::Some(a) {
        Option::None => b,
        Option::Some(v) => v + b,
    } : uint8) == 0;
}

theorem typed_literals() {
    let sum: uint32 = 2147483647 + 1;
    let least: int128 = -170141183460469231731687303715884105728;
    let greatest: uint128 = 340282366920938463463374607431768211455;
    ensures sum == (2147483647 + 1 : uint32);
    ensures sum == 2147483648u32;
    ensures type_of(least) == type(int128);
    ensures least == (-170141183460469231731687303715884105728 : int128);
    ensures type_of(greatest) == type(uint128);
    ensures greatest == (340282366920938463463374607431768211455 : uint128);
}
```

```expect
pass
```
