# Multiplication by two need not be injective

```click
import click::integer;

theorem invalid<T: uintn>(x: T, y: T) {
    requires (2 * x : T) == (2 * y : T);
    ensures x == y by {
        deduce((2 * x : T) == (2 * y : T));
    }
}
```

```expect
fail: listed premises
```
