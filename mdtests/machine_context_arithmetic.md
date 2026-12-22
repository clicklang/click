# A type context fixes operations inside its parentheses

```click
function identity<T>(x: T) -> T { x }

theorem reflexive<T>(x: T) { ensures x == x; }

theorem wrap(x: uint32) {
    requires x == 4294967295u32;
    let w = (x + 1 : uint32);
    ensures type_of(w) == type(uint32);
    ensures w == 0;
    ensures (x + 1 : uint32) == 0;
    ensures (x + 1 : Integer) == 4294967296;
    ensures (x + 1 : uint32) + 1 == 1;
    ensures (x + 1 : uint32) < (x + 1 : Integer);
    ensures type_of((x + 1 : uint32)) == type(uint32) by {
        apply(reflexive((x + 1 : uint32)));
        close();
    }
    ensures tag(pack((x + 1 : uint32))) == type(uint32);
    ensures identity((x + 1 : uint32)) == 0 by {
        reveal(identity((x + 1 : uint32)));
        close();
    }
}

theorem literals() {
    ensures (255 + 1 : uint8) == 0;
    ensures (127 + 1 : int8) == (-128 : int8);
    ensures (65535 * 2 : uint16) == 65534;
    ensures (-32768 - 1 : int16) == 32767;
    ensures (4294967295 + 1 : uint32) == 0;
    ensures (18446744073709551615 + 1 : uint64) == 0;
    ensures (-2147483648 : int32) < 0;
    ensures (-9223372036854775808 : int64) < 0;
    ensures type_of((2147483647 + 1 : int32)) == type(int32);
}

theorem conditional(x: uint8, y: uint8) {
    requires x == 255;
    ensures (if x == 255 { x + 1 } else { y } : uint8) == 0 by {
        have (x + 1 : uint8) == 0u8 by {
            rewrite(x, 255u8);
            close();
        }
        close();
    }
}

```

```expect
pass
```
