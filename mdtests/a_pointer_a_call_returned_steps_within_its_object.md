# A pointer a call returned steps within its object

The result of `id` reaches every place of a local, a global or an allocation, its
end included. After its local has ended it may be moved, and assigned again.

```c filename=t.c
#include <stdlib.h>

int *id(int *q) { return q; }

int g[2];

int in_a_local(int i) {
    int a[4];
    int *r = id(a + 2);
    int *first = r - 2;
    int *end = r + 2;
    if (i < 0 || i > 4) return 0;
    int *s = first + i;
    return 0;
}

int in_a_global(void) {
    int *r = id(g);
    int *end = r + 2;
    return 0;
}

int in_an_allocation(int n) {
    if (n < 1 || n > 100) return 0;
    int *m = malloc(n * sizeof(int));
    if (m == 0) return 0;
    int *r = id(m);
    int *end = r + n;
    free(m);
    return 0;
}

int assigned_again(void) {
    int k = 1;
    int *e = 0;
    {
        int l = 1;
        e = id(&l);
    }
    int *moved = e;
    e = &k;
    return e == &k;
}
```

```click
verifying "t.c";

int32* id(int32* q) { ensures result == q; }

int32 in_a_local(int32 i) { ensures result == 0; }
int32 in_a_global() { ensures result == 0; }
int32 in_an_allocation(int32 n) { ensures result == 0; }
int32 assigned_again() { ensures result == 1; }
```

```expect
pass
```
