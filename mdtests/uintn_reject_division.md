# A quotient with a possibly zero divisor has no upper bound from the dividend

```click
import click::integer;

theorem invalid<T: uintn>(x: T, y: T) {
    ensures (x / y : T) <= x;
}
```

```expect
fail: could not establish
```
