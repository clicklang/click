# a resource at the next struct is not the one after

The call takes `three(b + 1)` with `b` at `a + 1`, which is `three(a + 2)`.

```c filename=a_resource_at_the_next_struct_is_not_the_one_after.c
struct box { int *p; int n; };
void keep_next(struct box *b);

int f(struct box *a) {
    keep_next(a + 1);
    return 0;
}
```

```click
verifying "a_resource_at_the_next_struct_is_not_the_one_after.c";

resource three(b: struct box*) {
    owns *b;
    fact b->n == 3;
}

extern void keep_next(struct box* b) { owns three(b + 1); }

int32 f(struct box* a) {
    owns three(a + 1);
}
```

```expect
fail: missing resource fact `owns three(&a[2].p)`
```
