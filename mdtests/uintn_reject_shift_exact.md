# Left shifts discard the upper bits

```click
import click::integer;

theorem invalid<T: uintn>(x: T, y: T) {
    ensures to_integer((x << 1 : T)) == 2 * to_integer(x);
}
```

```expect
fail: could not establish
```
