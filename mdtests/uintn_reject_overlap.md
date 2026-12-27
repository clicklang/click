# The carry-free identity needs disjoint operands

```click
import click::integer;

theorem invalid<T: uintn>(x: T, y: T) {
    ensures (x | y : T) == (x + y : T);
}
```

```expect
fail: could not establish
```
