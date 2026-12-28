# Exact conversion consumes a mathematical Integer

```click
import click::integer;

theorem invalid<T: uintn>(x: T) {
    ensures integer::from_integer<T>(x) == x;
}
```

```expect
fail: expects Integer
```
