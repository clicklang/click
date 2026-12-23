# a resource clause may read a cell that a nested resource owns

`vector` does not own `*p` itself: `header(p)` does. No other owner can change
the length while `vector` is folded, so the range may use it, whichever clause
comes first, and so may the arguments of another nested resource.

```c filename=nested_owner_length.c
struct vec { int n; int *d; };
int first(struct vec *p) { return p->n; }
int second(struct vec *p) { return p->n; }
int third(struct vec *p) { return p->n; }
```

```click
resource header(p: struct vec*) {
    owns *p;
    fact 0 <= p->n;
}

resource cells(d: int32*, n: int32) {
    owns d[0..n];
}

resource outer_header(p: struct vec*) {
    owns header(p);
}

resource vector(p: struct vec*) {
    owns header(p);
    owns (p->d)[0..p->n];
}

resource vector_cells_first(p: struct vec*) {
    owns cells(p->d, p->n);
    owns header(p);
}

resource vector_two_levels(p: struct vec*) {
    owns outer_header(p);
    owns (p->d)[0..p->n];
}

verifying "nested_owner_length.c";

int32 first(struct vec* p) {
    owns vector(p);
    ensures 0 <= result;
} by {
    unfold(vector(p));
    unfold(header(p));
    step_until(function.exit);
    fold(header(p));
    fold(vector(p));
    close();
}

int32 second(struct vec* p) {
    owns vector_cells_first(p);
    ensures 0 <= result;
} by {
    unfold(vector_cells_first(p));
    unfold(header(p));
    step_until(function.exit);
    fold(header(p));
    fold(vector_cells_first(p));
    close();
}

int32 third(struct vec* p) {
    owns vector_two_levels(p);
    ensures 0 <= result;
} by {
    unfold(vector_two_levels(p));
    unfold(outer_header(p));
    unfold(header(p));
    step_until(function.exit);
    fold(header(p));
    fold(outer_header(p));
    fold(vector_two_levels(p));
    close();
}
```

```expect
pass
```
