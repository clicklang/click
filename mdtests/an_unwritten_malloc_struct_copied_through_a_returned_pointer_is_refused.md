# An unwritten `malloc` struct copied through a returned pointer is refused

`q` names the block `p` allocated, which nothing wrote.

```c filename=copy.c
#include <stdlib.h>
struct s { char tag; int x; };
struct s *same(struct s *p) {
    return p;
}
int f(void) {
    struct s *p = malloc(sizeof(struct s));
    struct s u;
    if (!p) return 1;
    struct s *q = same(p);
    u = *q;
    free(p);
    int k = 0;
    if (u.x > 0) k = 1;
    if (u.x <= 0) k = k + 1;
    return k;
}
```

```click
verifying "copy.c";

struct s* same(struct s* p) {
    ensures result == p;
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
