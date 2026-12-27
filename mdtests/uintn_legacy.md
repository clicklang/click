# Each original wrapping helper still opens once

```click
import click::integer;

theorem legacy_uint32(x: uint32, y: uint32) {
    ensures integer::uint32_wrapping_add(x, y) == (x + y : uint32) by {
        reveal(integer::uint32_wrapping_add(x, y));
        close();
    }
    ensures integer::uint32_wrapping_sub(x, y) == (x - y : uint32) by {
        reveal(integer::uint32_wrapping_sub(x, y));
        close();
    }
    ensures integer::uint32_wrapping_mul(x, y) == (x * y : uint32) by {
        reveal(integer::uint32_wrapping_mul(x, y));
        close();
    }
}

theorem legacy_uint64(x: uint64, y: uint64) {
    ensures integer::uint64_wrapping_add(x, y) == (x + y : uint64) by {
        reveal(integer::uint64_wrapping_add(x, y));
        close();
    }
    ensures integer::uint64_wrapping_sub(x, y) == (x - y : uint64) by {
        reveal(integer::uint64_wrapping_sub(x, y));
        close();
    }
    ensures integer::uint64_wrapping_mul(x, y) == (x * y : uint64) by {
        reveal(integer::uint64_wrapping_mul(x, y));
        close();
    }
}
```

```expect
pass
```
