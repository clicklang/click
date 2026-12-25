# An exact conversion needs a range proof even in a reflexive equality

```click
import click::integer;

theorem invalid<T: uintn>() {
    ensures integer::from_integer<T>(-1) == integer::from_integer<T>(-1);
}
```

```expect
fail: denotes a value only where
```
