# A joined piece under another name is cut where the resource ends it

The cells `a[2]` and `a[3]` join into `a[2..4]`. The resource names the block
`p->d` and needs the first of them.

```c filename=a_joined_piece_under_another_name_is_cut_where_the_resource_ends_it.c
struct s {
    int *d;
    int n;
};

void grow(struct s *p, int *a) {
    p->n = 3;
}
```

```click
verifying "a_joined_piece_under_another_name_is_cut_where_the_resource_ends_it.c";

resource buf(p: struct s*) {
    owns *p;
    owns p->d[0..p->n];
}

void grow(struct s* p, int32* a) {
    owns buf(p);
    consumes a[2..3];
    owns a[3..4];
    requires p->d == a;
    requires p->n == 2;
} by {
    with (buf(p)) {
        step();
    }
}
```

```expect
pass
```
