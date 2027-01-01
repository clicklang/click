# A pointer is offset while its `realloc` is undecided

The field holds `p`. Until `t` is tested the block may have been freed, and `p + 1` is still computed
from the same value and compared with null.
`a_pointer_cannot_be_compared_while_its_realloc_is_undecided.md` compares it with the new block.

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

int32 f(struct s* s) { owns s->q; ensures result == 0 or result == 1; }
```

```expect
pass
```
