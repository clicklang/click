# An application at an earlier point opens there

`reveal(at(point, val(p)))` reads the whole equation at that point, so a field
read keeps the state the application names.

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
    step();
    have at(statement(0).exit, val(p)) == 1 by {
        reveal(at(statement(0).exit, val(p)));
        close();
    }
    have val(p) == 2 by { reveal(val(p)); close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
