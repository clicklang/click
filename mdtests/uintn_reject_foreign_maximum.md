# A different type's maximum cannot pay this conversion's upper bound

```click
import click::integer;

theorem invalid<T: uintn, U: uintn>(n: Integer) {
    requires 0 <= n;
    requires n <= integer::max<U>();
    ensures integer::from_integer<T>(n) == integer::from_integer<T>(n);
}
```

```expect
fail: denotes a value only where
```
