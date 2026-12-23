# A field read stays at the state its argument names

`at(statement(0).exit, val(p))` is the value of `p->x` after the first store.
Opening it with the argument written in the parameter's place would read
`p->x` in current memory, making the old value equal to the new one.

```c filename=reveal.c
struct cell { int x; int y; };

void overwrite(struct cell *p) {
    p->x = 1;
    p->x = 2;
}
```

```click
verifying "reveal.c";

function val(p: struct cell*) -> int32 { p->x }

void overwrite(struct cell* p) {
    owns *p;
    ensures p->x == 2;
} by {
    step();
    have val(p) == 1 by { reveal(val(p)); close(); }
    step();
    have at(statement(0).exit, val(p)) == 2 by {
        reveal(val(at(statement(0).exit, p)));
        close();
    }
    step_until(function.exit);
    close();
}
```

```expect
fail:cannot open `val` at an argument from an earlier state
```
