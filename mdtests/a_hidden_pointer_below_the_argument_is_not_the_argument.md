# A hidden pointer below the argument is not the argument

The body says that the block it hides starts four bytes before `x`. That does
not give `x` two addresses.

```c filename=t.c
int f(int *x) { return (unsigned long)x + 4 == (unsigned long)x; }
```

```click
verifying "t.c";

resource c(x: int32*) {
    let q: int32* where 0 == 0;
    owns q[0..4];
    fact address(q) + 4 == address(x);
}

int32 f(int32* x) {
    owns c(x);
    ensures result == 1;
} by {
    step_until(function.exit);
    have address(x) + 4 == address(x) by { close(); }
    close();
}
```

```expect
fail: could not establish `(address(x) + 4) == address(x)`
```
