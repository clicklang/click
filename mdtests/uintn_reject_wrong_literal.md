# A concrete conversion needs a nonnegative operand

```click
import click::integer;

theorem invalid() {
    ensures integer::from_integer<uint8>(-1) == 255;
}
```

```expect
fail: exact conversion to `uint8` requires an Integer from 0 through 255
```
