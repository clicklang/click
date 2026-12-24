# A right shift also needs a count below the width

```click
import click::integer;

theorem invalid<T: uintn>(x: T, y: T) {
    ensures (x >> y : T) <= x;
}
```

```expect
fail: to_integer(y) < click::integer::bits<T>()
```
