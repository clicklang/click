# A mathematical Integer division is refused as unsupported

Integer `/` and `%` have no specification form yet. A clause that divides an
Integer, such as `to_integer(a) / 2`, is refused as that, rather than by its
Integer operand read as a C value ("unknown function `to_integer`").

```click
theorem t(a: int32) {
    ensures to_integer(a) / 2 == 0;
}
```

```expect
fail: mathematical Integer `/` is not supported
```
