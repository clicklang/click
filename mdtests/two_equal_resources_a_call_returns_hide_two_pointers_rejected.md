# Two equal resources a call returns hide two pointers

Equal arguments do not make the hidden pointers equal.

```c filename=t.c
void g(void);
void f(void) { g(); }
```

```click
verifying "t.c";
resource leaf(p: int32*) { owns p[0..1]; }
resource r(k: int32) { let q: int32* where 0 == 0; owns leaf(q); }
extern void g() {
    owns r(0);
    owns r(0);
}
void f() {
    owns r(0);
    owns r(0);
} by {
    step();
    let { q: x } = unfold(r(0));
    let { q: y } = unfold(r(0));
    have x == y by { close(); }
    fold(r(0));
    fold(r(0));
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `x == y`
```
