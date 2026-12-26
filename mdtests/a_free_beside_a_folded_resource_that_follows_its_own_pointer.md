# a free beside a folded resource that follows its own pointer

`vec(v)` owns the bytes `v->data` points to, so what it covers is read from
memory and its containment facts name the state it is held since. The `free`
asks for them under that name. The second `free` asks in a later state.

```c filename=a_free_beside_a_folded_resource_that_follows_its_own_pointer.c
#include <stdlib.h>
struct vec { int *data; int len; };
void f(struct vec *v, int *a, int *b) {
    free(a);
    free(b);
}
```

```click
verifying "a_free_beside_a_folded_resource_that_follows_its_own_pointer.c";

resource vec(v: struct vec*) {
    owns *v;
    owns v->data[0..4];
}

void f(struct vec* v, int32* a, int32* b) {
    owns vec(v);
    consumes allocation(a, 4);
    consumes a[0..1];
    consumes allocation(b, 4);
    consumes b[0..1];
} by {
    step();
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
