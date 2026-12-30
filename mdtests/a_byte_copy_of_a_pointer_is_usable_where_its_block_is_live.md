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
verifying "t.c";

int32 after_a_failure(int32** a) {
    owns a[0..4];
    ensures 0 == 0;
}
int32 replaced(int32** a) {
    owns a[0..4];
    ensures result == 1 or result == 0;
}
int32 another(int32** a, int32* q) {
    owns a[0..4];
    ensures 0 == 0;
}
```

```expect
pass
```
