# The power of two must belong to the count used by the right shift

```click
import click::integer;

theorem invalid<T: uintn>(x: T, k: T, j: T) {
    requires to_integer(k) < integer::bits<T>();
    requires to_integer(j) < integer::bits<T>();
    ensures (x >> k : T) == (x / (1 << j) : T);
}
```

```expect
fail: could not establish
```
