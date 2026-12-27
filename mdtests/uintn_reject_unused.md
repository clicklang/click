# A theorem checked without callers may not assume a particular width

```click
import click::integer;

theorem invalid<T: uintn>() {
    ensures integer::bits<T>() == 32;
}
```

```expect
fail: could not establish
```
