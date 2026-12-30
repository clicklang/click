# An allocation stored in a global beside a held block

`h = malloc(4)` allocates and stores in one step. Holding `allocation(p, 4)`,
the function may free `p` later, so the store records what it left alone, from
the point before the allocation.

```c filename=t.c
#include <stdlib.h>
int *h;
int straight(int *p) {
    h = malloc(4);
    int *t = h;
    if (t) free(t);
    return *p;
}
int each_pass(int *p) {
    for (int i = 0; i < 3; i++) {
        h = malloc(4);
        int *t = h;
        if (t) free(t);
    }
    return *p;
}
int in_a_switch(int *p, int c) {
    switch (c) {
    case 1:
        h = calloc(1, 4);
        int *t = h;
        if (t) free(t);
        break;
    default:
        break;
    }
    return *p;
}
```

```click
verifying "t.c";
int32 straight(int32* p) {
    owns p[0..1];
    owns allocation(p, 4);
    owns h;
    ensures result == old(*p);
}
int32 each_pass(int32* p) {
    owns p[0..1];
    owns allocation(p, 4);
    owns h;
    ensures result == old(*p);
}
int32 in_a_switch(int32* p, int32 c) {
    owns p[0..1];
    owns allocation(p, 4);
    owns h;
    ensures result == old(*p);
}
```

```expect
pass
```
