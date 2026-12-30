# A shift in a generic resource does not end a type list

In `Scale < T >> 1` the `<` compares and `T` is the value 20. Read as a list of
type arguments, `T` would become the type argument `Scale`, whose name the value
5 has.

```c filename=noop.c
int noop(void) { return 0; }
```

```click
verifying "noop.c";

spec enum Scale { Unit }

resource at_least_half<T>(T: uint32, Scale: uint32) {
    fact not (Scale < T >> 1);
}

int noop() {
    produces at_least_half<Scale>(20, 5);
} by {
    fold(at_least_half<Scale>(20, 5));
    step_until(function.exit);
    close();
}
```

```expect
fail: requires not 5 < (20 >> 1)
```
