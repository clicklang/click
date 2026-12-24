# An unguarded unsigned successor need not be larger

```click
import click::integer;

theorem invalid<T: uintn>(x: T) {
    ensures (x + 1 : T) > x;
}
```

```expect
fail: could not establish
```
