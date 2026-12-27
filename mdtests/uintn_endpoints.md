# Unsigned widths, parent bounds and endpoint laws are available at an arbitrary word

```click
import click::integer;

theorem existing<T: uintn>() {
    ensures uintn::bits<T>() == integer::bits<T>();
}

theorem widths<T: uintn>() {
    ensures uintn::bits<T>() == 8 or uintn::bits<T>() == 16 or
            uintn::bits<T>() == 32 or uintn::bits<T>() == 64 or
            uintn::bits<T>() == 128 by {
        apply(uintn::width<T>());
        close();
    }
    ensures IntRange::lo<T>() == 0 by {
        apply(uintn::endpoints<T>());
        close();
    }
    ensures IntRange::hi<T>() + 1 == 2 * int_range::half_range(uintn::bits<T>()) by {
        apply(uintn::endpoints<T>());
        close();
    }
}

function store<T: Packable>(x: T) -> any { pack(x) }

theorem forward<T: uintn>(x: T) {
    ensures tag(store(x)) == type(T) by { reveal(store(x)); close(); }
    ensures IntRange::clamp<T>(IntRange::value(x)) == x by {
        apply(IntRange::rebuild(x));
        close();
    }
}

theorem read_all() {
    ensures uintn::bits<uint8>() == 8;
    ensures uintn::bits<uint16>() == 16;
    ensures uintn::bits<uint32>() == 32;
    ensures uintn::bits<uint64>() == 64;
    ensures uintn::bits<uint128>() == 128;
}
```

```expect
pass
```
