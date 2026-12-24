# A bound on one input cannot discharge another addition's carry

```click
import click::integer;

theorem invalid<T: uintn>(x: T, y: T) {
    requires to_integer(y) < integer::max<T>();
    ensures (x + 1 : T) > x by {
        deduce(to_integer(y) < integer::max<T>());
    }
}
```

```expect
fail: listed premises
```
