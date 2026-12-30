# A pointer a call returned cannot be offset from a field while its realloc is undecided

The field holds what `same` returned, which is `p`.

```c filename=t.c
#include <stdlib.h>
struct s { int *q; };
int *same(int *q);
int f(struct s *s) {
    int *p = malloc(8);
    if (!p) return 0;
    s->q = same(p);
    int *t = realloc(p, 16);
    int r = s->q + 1 == 0;
    if (!t) { free(p); return r; }
    free(t);
    return r;
}
```

```click
verifying "t.c";

extern int32* same(int32* q) { ensures result == q; }

int32 f(struct s* s) { owns s->q; ensures 0 <= result; }
```

```expect
fail: use of a pointer into a block that `realloc` may have freed
```
