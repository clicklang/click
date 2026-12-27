# A difference somewhere is not a difference at every bit

```click
import click::integer;

theorem invalid<T: uintn>(x: T, y: T) {
    requires x != y;
    ensures (x & y : T) == 0 by { deduce(x != y); }
}
```

```expect
fail: listed premises
```
