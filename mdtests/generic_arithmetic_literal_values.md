# Exact defaults survive generic proof calls and packaging

The choice is visible at signed overflow, beyond the largest native
literal and in a match that distinguishes two numerically equal payloads.

```click
function identity<T>(v: T) -> T { v }
function first<T>(a: T, b: T) -> T { a }

theorem projection<T>(a: T, b: T) {
    ensures first(a, b) == a by {
        reveal(first(a, b));
        close();
    }
}

function kind(x: any) -> int32 {
    match x {
        pack<Integer>(_) => 1,
        pack<int32>(_) => 2,
        _ => 3,
    }
}

theorem values() {
    ensures first(2147483647 + 1, 0) == 2147483648 by {
        apply(projection(2147483647 + 1, 0));
        close();
    }
    ensures identity(-18446744073709551616) == -18446744073709551616 by {
        reveal(identity(-18446744073709551616));
        close();
    }
    ensures 18446744073709551616 == identity(18446744073709551616) by {
        reveal(identity(18446744073709551616));
        close();
    }
    ensures type_of(first(1, 18446744073709551616)) == type(Integer);
    ensures type_of(first(18446744073709551616, 1)) == type(Integer);
    ensures tag(pack(-2147483648)) == type(Integer);
    ensures unpack<Integer>(pack(2147483647 + 1)) == Option<Integer>::Some(2147483648) by {
        have (2147483647 + 1 : Integer) == 2147483648;
        close();
    }
    ensures kind(pack(1)) == 1 by {
        reveal(kind(pack(1)));
        close();
    }
    ensures kind(pack((1 : int32))) == 2 by {
        reveal(kind(pack((1 : int32))));
        close();
    }
}

theorem native() {
    ensures type_of(1u32) == type(uint32);
    ensures type_of(-9223372036854775808i64) == type(int64);
    ensures type_of(7 / 2) == type(int32);
    ensures type_of(7 % 2) == type(int32);
    ensures type_of(1 << 2) == type(int32);
    ensures type_of(1 & 2) == type(int32);
    ensures type_of(1 as uint8) == type(uint8);
    ensures tag(pack(to_integer(1))) == type(Integer);
}
```

```expect
pass
```
