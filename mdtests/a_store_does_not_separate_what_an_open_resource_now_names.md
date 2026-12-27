# A store does not separate what an open resource now names

`ind(b)` is open in the `with`, and the first store points `b->p` at `z`, which
nobody here owns. The clauses of `ind(b)` then name `z[0..1]`, but that is not
memory the function holds, so the store to `*y` does not show that `z` is apart
from `y`. A caller may pass the same pointer for both.

```c filename=a_store_does_not_separate_what_an_open_resource_now_names.c
struct box { int32* p; };

int32 f(struct box* b, int32* y, int32* z) {
    int32* q = b->p;
    b->p = z;
    *y = 1;
    b->p = q;
    return z == y;
}
```

```click
verifying "a_store_does_not_separate_what_an_open_resource_now_names.c";

resource ind(b: struct box*) {
    owns b->p;
    owns b->p[0..1];
}

int32 f(struct box* b, int32* y, int32* z) {
    requires aligned(b, 8);
    owns ind(b);
    owns *y;
} by {
    with(ind(b)) {
        step();
        step();
        step();
        step();
        have separate(memory(z[0..1]), memory(*y)) by close();
        step();
    }
    step();
}
```

```expect
fail: could not establish `separate(memory(z[0..1]), memory(y[0..1]))`
```
