# A `realloc` keeps the other fields of the record

The block's pointer is one field of a structure the function owns. Growing the
block leaves the fields beside it as they were.

```c filename=record.c
#include <stdlib.h>
struct pb { char *buf; int bpos; int size; int *next; };
int grow(struct pb *p, int n) {
    char *t;
    if (!(t = (char *)realloc(p->buf, n))) return -1;
    p->size = n;
    p->buf = t;
    return 0;
}
```

```click
verifying "record.c";

resource buffer(p: struct pb *) {
    owns *p;
    fact p->buf != 0;
    fact 0 < p->size;
    owns allocation(p->buf, p->size);
    owns uninitialized(p->buf[0..p->size]);
}

int32 grow(struct pb *p, int32 n) {
    requires p != 0;
    requires 0 < n;
    owns buffer(p);
    ensures p->bpos == old(p->bpos);
    ensures p->next == old(p->next);
} by {
    unfold(buffer(p));
    step();
    step();
    step();
    if t != 0 {
        have p->bpos == old(p->bpos);
        step_until(function.exit);
        have p->bpos == old(p->bpos);
        fold(buffer(p));
        close();
    } else {
        step_until(function.exit);
        fold(buffer(p));
        close();
    }
}
```

```expect
pass
```
