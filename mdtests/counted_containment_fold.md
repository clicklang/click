# Closing a scope with zero units cannot establish containment

```c filename=bag.c
void f(int *x) {}
```

```click
verifying "bag.c";

resource cell(x: int32*) { owns *x; }
resource bag(x: int32*, n: int32) { owns n of cell(x); }

void f(int32* x) {
    produces bag(x, 0);
    ensures contains(bag(x, 0), cell(x));
} by {
    fold(bag(x, 0));
    with(bag(x, 0)) { }
    have contains(bag(x, 0), cell(x)) by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `contains(bag(x, 0), cell(x))`
```
