# A remainder cannot be bounded by zero

```click
import click::integer;

theorem invalid<T: uintn>(x: T, y: T) {
    ensures (x % 0 : T) < 1;
}
```

```expect
fail: could not establish
```
