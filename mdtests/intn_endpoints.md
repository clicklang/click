# Signed widths, parent bounds and endpoint laws are available at an arbitrary word

```click
theorem widths<T: intn>() {
    ensures intn::bits<T>() == 8 or intn::bits<T>() == 16 or
            intn::bits<T>() == 32 or intn::bits<T>() == 64 or
            intn::bits<T>() == 128 by {
        apply(intn::width<T>());
        close();
    }
    ensures IntRange::lo<T>() == -int_range::half_range(intn::bits<T>()) by {
        apply(intn::endpoints<T>());
        close();
    }
    ensures IntRange::hi<T>() + 1 == int_range::half_range(intn::bits<T>()) by {
        apply(intn::endpoints<T>());
        close();
    }
}

function store<T: Packable>(x: T) -> any { pack(x) }

theorem forward<T: intn>(x: T) {
    ensures tag(store(x)) == type(T) by { reveal(store(x)); close(); }
    ensures IntRange::clamp<T>(IntRange::value(x)) == x by {
        apply(IntRange::rebuild(x));
        close();
    }
}

theorem read_all() {
    ensures intn::bits<int8>() == 8;
    ensures intn::bits<int16>() == 16;
    ensures intn::bits<int32>() == 32;
    ensures intn::bits<int64>() == 64;
    ensures intn::bits<int128>() == 128;
}
```

```expect
pass
```
