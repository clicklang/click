# A grown resource is not separate from what a new part may reach

The vector takes in `d[0]`, which `y` can point to. The fold says that its parts
contain it, but nothing separates the new part from `*y`.

```c filename=t.c
void f(int *n, int *d, int *y) {
    *n = 1;
}
```

```click
import click::separation;

resource vec(n: int32*, d: int32*) {
    field tag: int32;
    owns *n;
    owns d[0..*n];
    fact 0 <= *n;
    fact *n <= 1;
}

verifying "t.c";

void f(int32* n, int32* d, int32* y) {
    owns v: vec(n, d);
    consumes d[0..1];
    requires *n == 0;
    requires separate(v, memory(*y));
    requires separate(memory(*n), memory(*y));
    ensures separate(v, memory(*y));
} by {
    unfold(v);
    step();
    fold(v);
    have contains(memory(*n) * memory(d[0..*n]), v) by { close(); }
    have separate(memory(*n) * memory(d[0..*n]), memory(*y)) by {
        apply(separation::separate_star(memory(*n), memory(d[0..*n]), memory(*y)));
        close();
    }
    have separate(v, memory(*y)) by {
        have contains(memory(*y), memory(*y)) by {
            apply(separation::contains_refl(memory(*y)));
            close();
        }
        apply(separation::separate_restrict(
            memory(*n) * memory(d[0..*n]), memory(*y), v, memory(*y)));
        close();
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `separate(memory(d[0..*n]), memory(y[0..1]))`
```
