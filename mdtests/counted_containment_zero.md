# An empty bag cannot separate a cell from its own memory

The integer is held beside the bag. Projecting even one cell from the
bag would let the proof restrict that separation to the integer itself.

```c filename=empty.c
void f(int *x, int n) {}
```

```click
import click::separation;
verifying "empty.c";

resource cell(x: int32*) { owns *x; }
resource bag(x: int32*, n: int32) { owns n of cell(x); }

void f(int32* x, int32 n) {
    requires n == 0;
    owns bag(x, n);
    owns *x;
    ensures separate(cell(x), memory(*x));
} by {
    have contains(bag(x, n), cell(x)) by close();
    have separate(bag(x, n), memory(*x)) by close();
    have contains(memory(*x), memory(*x)) by {
        apply(separation::contains_refl(memory(*x)));
        close();
    }
    have separate(cell(x), memory(*x)) by {
        apply(separation::separate_restrict(bag(x, n), memory(*x), cell(x), memory(*x)));
        close();
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `contains(bag(x, n), cell(x))`
```
