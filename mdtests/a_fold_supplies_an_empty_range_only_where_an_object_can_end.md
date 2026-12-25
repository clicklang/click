# A fold supplies an empty range only where an object can end

Unfolding `none(p, a)` tells the holder that `a` elements fit in an object, so
folding it over an empty range has to show that. Nothing bounds `a` here.

```c filename=empty.c
void make(int *p, unsigned long a) {}
```

```click
resource none(p: int32*, a: uint64) {
    owns p[a..a];
}

verifying "empty.c";

void make(int32 *p, uint64 a) {
    produces none(p, a);
} by {
    fold(none(p, a));
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact `owns p[a..a]`
```
