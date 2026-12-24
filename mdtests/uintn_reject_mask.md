# A different mask does not justify dropping a word mask

```click
import click::integer;

theorem invalid<T: uintn>(x: T, y: T) {
    requires (x & y : T) == 0;
    ensures (x & y : T) == x by { deduce((x & y : T) == 0); }
}
```

```expect
fail: listed premises
```
