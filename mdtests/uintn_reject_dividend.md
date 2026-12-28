# The quotient and remainder must have the same dividend

```click
import click::integer;

theorem invalid<T: uintn>(x: T, y: T, z: T) {
    requires y != 0;
    ensures to_integer(x) == to_integer((x / y : T)) * to_integer(y) + to_integer((z % y : T)) by {
        deduce(y != 0);
    }
}
```

```expect
fail: listed premises
```
