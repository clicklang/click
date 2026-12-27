# A guard for one shift count supplies no bound on another

```click
import click::integer;

theorem invalid<T: uintn>(x: T, k: T, j: T) {
    requires to_integer(j) < integer::bits<T>();
    ensures (x >> k : T) == (x >> k : T);
}
```

```expect
fail: to_integer(k) < click::integer::bits<T>()
```
