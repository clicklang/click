# A byte copy of a pointer is usable where its block is live

After a failed `realloc` the old block is still live, so its copy in `a[1]` can be
compared (`after_a_failure`). A copy that is replaced before the `realloc`, and a
copy of a pointer to another block, are not to the resized block.

```c filename=t.c
#include <stdlib.h>
#include <string.h>
int after_a_failure(int **a) {
    int *m = malloc(8);
    if (m == 0) return 0;
    memcpy(&a[1], &m, 8);
    int *t = realloc(m, 16);
    if (t == 0) { int r = a[1] == 0; free(m); return r; }
    free(t);
    return 0;
}
int replaced(int **a) {
    int *m = malloc(8);
    if (m == 0) return 0;
    memcpy(&a[1], &m, 8);
    a[1] = 0;
    int *t = realloc(m, 16);
    int r = a[1] == 0;
    if (t == 0) { free(m); return r; }
    free(t);
    return r;
}
int another(int **a, int *q) {
    int *m = malloc(8);
    if (m == 0) return 0;
    memcpy(&a[1], &q, 8);
    int *t = realloc(m, 16);
    int r = a[1] == 0;
    if (t == 0) { free(m); return r; }
    free(t);
    return r;
}
```

```click
import click::bytes;

verifying "t.c";

int32 after_a_failure(int32** a) {
    owns a[0..4];
    ensures 0 == 0;
} by {
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step_until(call(memcpy, 0).entry);
    apply(bytes::decode_pointer(&m));
    have defined((&m)[0]) by { close(); }
    step();
    apply(bytes::decode_pointer(&a[1]));
    have defined(a[1]) by { close(); }
}
int32 replaced(int32** a) {
    owns a[0..4];
    ensures result == 1 or result == 0;
} by {
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step_until(call(memcpy, 0).entry);
    apply(bytes::decode_pointer(&m));
    have defined((&m)[0]) by { close(); }
    step();
    apply(bytes::decode_pointer(&a[1]));
    have defined(a[1]) by { close(); }
}
int32 another(int32** a, int32* q) {
    owns a[0..4];
    ensures 0 == 0;
} by {
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step_until(call(memcpy, 0).entry);
    apply(bytes::decode_pointer(&q));
    have defined((&q)[0]) by { close(); }
    step();
    apply(bytes::decode_pointer(&a[1]));
    have defined(a[1]) by { close(); }
}
```

```expect
pass
```
