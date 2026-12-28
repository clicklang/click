# Rewriting preserves unsigned arguments, complements and shift widths

```click
import click::integer;

function complement<S: uintn, D: uintn>(x: S) -> D {
    let inverted: S = ~x;
    integer::wrapping_from<D>(to_integer(inverted))
}

function shift<S: uintn, D: uintn>(x: S) -> D {
    let shifted: S = x << 2;
    integer::wrapping_from<D>(to_integer(shifted))
}

predicate same<T: uintn>(x: T, y: T) { x == y }

theorem complement_low_byte() {
    let x: uint32 = 2147483667;
    let y: uint8 = complement<uint32, uint8>(x);
    ensures y == (236 : uint8) by {
        reveal(complement<uint32, uint8>(x));
        have (~x : uint32) == (2147483628 : uint32) by close();
        close();
    }
}

theorem byte_shift() {
    let x: uint8 = 147;
    let y: uint8 = shift<uint8, uint8>(x);
    ensures y == (76 : uint8) by {
        reveal(shift<uint8, uint8>(x));
        have (x << 2 : uint8) == (76 : uint8) by close();
        close();
    }
}

theorem rewritten_argument(x: uint32) {
    requires x == (2147483667 : uint32);
    ensures same<uint32>(x, 2147483667) by {
        rewrite(x, (2147483667 : uint32));
        reveal(same<uint32>(2147483667, 2147483667));
        close();
    }
    ensures complement<uint32, uint8>(x) == (236 : uint8) by {
        have complement<uint32, uint8>(2147483667) == (236 : uint8) by {
            reveal(complement<uint32, uint8>(2147483667));
            close();
        }
        rewrite(x, (2147483667 : uint32));
        close();
    }
}

theorem rewritten_observation(x: uint64) {
    requires x == 9223372036854775827u64;
    ensures integer::wrapping_from<uint8>(to_integer((~x : uint64))) == (236 : uint8) by {
        rewrite(x, 9223372036854775827u64);
        close();
    }
}
```

```expect
pass
```
