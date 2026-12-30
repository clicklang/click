# An allocation may be assigned to a member inside a condition

The block is stored in a structure field and tested by the same expression, as
`if (!(p->buf = (char *)malloc(p->size)))` does.

```c filename=member.c
#include <stdlib.h>
struct box { char *p; int n; };
struct ints { int *p; };
int bytes(struct box *b) {
    b->n = 16;
    if (!(b->p = (char *)malloc(b->n))) return 0;
    b->p[0] = 7;
    int r = b->p[0];
    free(b->p);
    b->p = 0;
    return r - 7;
}
int words(struct ints *b) {
    if (!(b->p = (int *)malloc(4 * sizeof(int)))) return 0;
    b->p[1] = 7;
    int r = b->p[1];
    free(b->p);
    b->p = 0;
    return r - 7;
}
```

```click
verifying "member.c";

int32 bytes(struct box* b) {
    owns b->p;
    owns b->n;
    ensures result == 0;
}

int32 words(struct ints* b) {
    owns b->p;
    ensures result == 0;
}
```

```expect
pass
```
