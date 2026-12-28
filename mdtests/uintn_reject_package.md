# An evaluated package retains the exact conversion's obligations

```click
import click::integer;

theorem invalid<T: uintn>() {
    ensures tag(pack(integer::from_integer<T>(-1))) == type(T);
}
```

```expect
fail: denotes a value only where
```
