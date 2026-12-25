# Proving that the dividend is nonzero leaves the divisor unconstrained

```click
import click::integer;

theorem invalid<T: uintn>(x: T, y: T) {
    requires x != 0;
    ensures (x % y : T) < y by { deduce(x != 0); }
}
```

```expect
fail: listed premises
```
