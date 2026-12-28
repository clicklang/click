# A cell a grown resource took is not kept

The resource takes `a[2]` under the name `p->d`, so the caller cannot get it back
under the name `a`.

```c filename=a_cell_a_grown_resource_took_is_not_kept_rejected.c
struct s {
    int *d;
    int n;
};

void grow(struct s *p, int *a) {
    p->n = 3;
}
```

```click
verifying "a_cell_a_grown_resource_took_is_not_kept_rejected.c";

resource buf(p: struct s*) {
    owns *p;
    owns p->d[0..p->n];
}

void grow(struct s* p, int32* a) {
    owns buf(p);
    consumes a[2..3];
    produces a[2..4]; consumes a[3..4];
    requires p->d == a;
    requires p->n == 2;
} by {
    with (buf(p)) {
        step();
    }
}
```

```expect
fail: missing
```
