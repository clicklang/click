# The modulus of an independent parameter cannot exclude a carry

```click
import click::integer;

theorem invalid<T: uintn, U: uintn>(x: T) {
    requires to_integer(x) < integer::max<U>();
    ensures (x + 1 : T) > x by {
        deduce(to_integer(x) < integer::max<U>());
    }
}
```

```expect
fail: listed premises
```
