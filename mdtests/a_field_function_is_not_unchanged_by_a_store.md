# A store to a field changes a function that reads it

The implicit proof must not close `old(val(p)) == val(p)` by opening both
sides in current memory.

```c filename=reveal.c
struct cell { int x; int y; };

void overwrite(struct cell *p) {
    p->x = 2;
}
```

```click
verifying "reveal.c";

function val(p: struct cell*) -> int32 { p->x }

void overwrite(struct cell* p) {
    owns *p;
    ensures old(val(p)) == val(p);
}
```

```expect
fail:old(val(p)) == val(p)
```
