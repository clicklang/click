# The largest valid count is one less than the width

```click
import click::integer;

theorem invalid<T: uintn>(x: T, y: T) {
    requires to_integer(y) <= integer::bits<T>();
    ensures (x << y : T) == (x << y : T);
}
```

```expect
fail: to_integer(y) < click::integer::bits<T>()
```
