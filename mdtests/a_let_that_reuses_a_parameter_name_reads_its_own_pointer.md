# A `let` that reuses a parameter's name does not read in its state

The inner `a` is `b`, the array as it is now. The theorem says nothing about
the entry array its parameter `a` is applied to.

```c filename=p.c
void f(int *p) { p[0] = 2; }
```

```click
verifying "p.c";

theorem second_is_two(a: int32*, b: int32*) {
    requires b[0] == 2;
    ensures let a = b; a[0] == 2 by { close(); }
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
fail:could not establish `old(p)[0] == 2`
```
