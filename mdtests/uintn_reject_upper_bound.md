# The modulus does not fit in its own format

```click
import click::integer;

theorem invalid<T: uintn>() {
    ensures integer::from_integer<T>(integer::modulus<T>()) == (0 : T);
}
```

```expect
fail: denotes a value only where
```
