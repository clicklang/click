# A signed 128-bit function result keeps its declared observation

```click
function keep(x: int128) -> int128 { x }
function zero(n: Integer) -> int128 { to_int128(0) }

theorem observed(x: int128, n: Integer) {
    ensures to_integer(keep(x)) == to_integer(x) by {
        reveal(keep(x));
        close();
    }
    ensures to_integer(zero(n)) == 0 by {
        reveal(zero(n));
        close();
    }
}
```

```expect
pass
```
