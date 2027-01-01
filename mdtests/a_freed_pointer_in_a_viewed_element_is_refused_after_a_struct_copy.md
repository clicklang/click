# A freed pointer in a viewed element is refused after a struct copy

`a[i]` holds the freed `p`. Copying `*s` into `*o` changes no element of `a`,
so reading `a[i]` afterwards still gives the freed pointer. gcc returns 1 at
`-O2`, not 7.

```c filename=t.c
#include <stdlib.h>
struct pair { int a; int b; };
int f(int **a, int i, int *p, struct pair *o, struct pair *s) {
    free(p);
    *o = *s;
    int *q = malloc(4);
    if (q == 0) return 7;
    int *t = a[i];
    if (a[i] == q) t = q;
    *q = 1;
    if (a[i] == q) *t = 7; else *q = 7;
    int x = *q;
    free(q);
    return x;
}
```

```click
verifying "t.c";

int32 f(int32** a, int32 i, int32* p, struct pair* o, struct pair* s) {
    views a[0..3];
    requires 0 <= i and i < 3;
    requires a[i] == p;
    consumes p[0..1];
    consumes allocation(p, 4);
    owns *o;
    views *s;
    ensures result == 7;
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
