# a free of the block a folded resource follows is refused

After `v->data = b`, the folded `vec(v)` owns the bytes of `b`. The `free`
cannot take them, and the facts `vec(v)` had before the store do not show that
it misses `b`.

```c filename=a_free_of_the_block_a_folded_resource_follows_is_refused.c
#include <stdlib.h>
struct vec { int *data; int len; };
void f(struct vec *v, int *b) {
    v->data = b;
    free(b);
}
```

```click
verifying "a_free_of_the_block_a_folded_resource_follows_is_refused.c";

resource vec(v: struct vec*) {
    owns *v;
    owns v->data[0..4];
}

void f(struct vec* v, int32* b) {
    owns vec(v);
    consumes allocation(b, 16);
    consumes b[0..4];
} by {
    with (vec(v)) {
        step();
    }
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact
```
