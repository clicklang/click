# Native ranges preserve both signedness and width

```click
theorem unsigned<T: uintn>(x: T) {
    ensures IntRange::value(x) == to_integer(x);
    ensures IntRange::clamp<T>(to_integer(x)) == x by {
        apply(IntRange::rebuild(x));
        close();
    }
}

theorem reads_int8(x: int8) {
    ensures IntRange::value(x) == to_integer(x);
    ensures IntRange::clamp<int8>(to_integer(x)) == x by {
        apply(IntRange::rebuild(x));
        close();
    }
}

theorem reads_int16(x: int16) {
    ensures IntRange::value(x) == to_integer(x);
    ensures IntRange::clamp<int16>(to_integer(x)) == x by {
        apply(IntRange::rebuild(x));
        close();
    }
}

theorem reads_int32(x: int32) {
    ensures IntRange::value(x) == to_integer(x);
    ensures IntRange::clamp<int32>(to_integer(x)) == x by {
        apply(IntRange::rebuild(x));
        close();
    }
}

theorem reads_int64(x: int64) {
    ensures IntRange::value(x) == to_integer(x);
    ensures IntRange::clamp<int64>(to_integer(x)) == x by {
        apply(IntRange::rebuild(x));
        close();
    }
}

theorem reads_int128(x: int128) {
    ensures IntRange::value(x) == to_integer(x);
    ensures IntRange::clamp<int128>(to_integer(x)) == x by {
        apply(IntRange::rebuild(x));
        close();
    }
}

theorem reads_uint8(x: uint8) {
    ensures IntRange::value(x) == to_integer(x);
    ensures IntRange::clamp<uint8>(to_integer(x)) == x by {
        apply(IntRange::rebuild(x));
        close();
    }
}

theorem reads_uint16(x: uint16) {
    ensures IntRange::value(x) == to_integer(x);
    ensures IntRange::clamp<uint16>(to_integer(x)) == x by {
        apply(IntRange::rebuild(x));
        close();
    }
}

theorem reads_uint32(x: uint32) {
    ensures IntRange::value(x) == to_integer(x);
    ensures IntRange::clamp<uint32>(to_integer(x)) == x by {
        apply(IntRange::rebuild(x));
        close();
    }
}

theorem reads_uint64(x: uint64) {
    ensures IntRange::value(x) == to_integer(x);
    ensures IntRange::clamp<uint64>(to_integer(x)) == x by {
        apply(IntRange::rebuild(x));
        close();
    }
}

theorem reads_uint128(x: uint128) {
    ensures IntRange::value(x) == to_integer(x);
    ensures IntRange::clamp<uint128>(to_integer(x)) == x by {
        apply(IntRange::rebuild(x));
        close();
    }
}
```

```expect
pass
```
