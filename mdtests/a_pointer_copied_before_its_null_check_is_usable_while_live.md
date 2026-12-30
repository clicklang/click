# A pointer copied before its null check is usable while its block is live

Freeing another block does not end this one, a new value replaces the old
pointer, and a failed `realloc` leaves the block as it was.

```c filename=t.c
#include <stdlib.h>
int *h;
int beside_another(void) {
    int *o = malloc(4);
    if (!o) return 0;
    int *t = malloc(4);
    h = t;
    if (!t) { free(o); return 0; }
    free(o);
    int r = h == 0;
    free(t);
    return r;
}
int overwritten(void) {
    int *t = malloc(4);
    h = t;
    if (!t) return 1;
    free(t);
    h = 0;
    return h == 0;
}
int after_a_failed_realloc(void) {
    int *p = malloc(4);
    h = p;
    if (!p) return 0;
    int *t = realloc(p, 16);
    if (!t) { int r = h == 0; free(p); return r; }
    free(t);
    return 0;
}
```

```click
verifying "t.c";
int32 beside_another() {
    owns h;
    ensures result == 0;
}
int32 overwritten() {
    owns h;
    ensures result == 1;
}
int32 after_a_failed_realloc() {
    owns h;
    ensures result == 0;
}
```

```expect
pass
```
