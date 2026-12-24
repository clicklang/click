# A match binding that reuses a parameter's name does not read in its state

The arm's `a` is `b`, the array as it is now, not the entry array the
theorem's parameter `a` is applied to, so the application is refused.

```c filename=p.c
void f(int *p) { p[0] = 2; }
```

```click
verifying "p.c";

spec enum Box { Empty, Full(int32*) }

theorem second_is_two(a: int32*, b: int32*) {
    requires b[0] == 2;
    ensures (match Box::Full(b) { Box::Empty => 2, Box::Full(a) => a[0] }) == 2
        by { close(); }
}

void f(int32* p) {
    owns p[0..1];
    requires p[0] == 1;
    ensures 0 == 1;
} by {
    step();
    step();
    apply(second_is_two(old(p), p));
    have old(p)[0] == 2 by { close(); }
    close();
}
```

```expect
fail:the arguments of theorem `second_is_two` name arrays at different states
```
