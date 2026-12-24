# A range premise in a replayed certificate must actually be available

```click
import click::integer;

theorem invalid<T: uintn>(x: T) {
    ensures (x + 1 : T) > x by {
        check_uintn(to_integer(x) < integer::max<T>());
    }
}
```

```expect
fail: `check_uintn` cited an unavailable premise
```
