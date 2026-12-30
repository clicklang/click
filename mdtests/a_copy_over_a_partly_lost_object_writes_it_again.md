# a copy over a partly lost object writes it again

`take` hands back one field, and `part` two elements, unwritten. A `memcpy` of
the whole object from written bytes writes them again.

```c filename=a_copy_over_a_partly_lost_object_writes_it_again.c
#include <string.h>
struct s { int x; int y; };
void take(struct s *a);
void part(int *a);

void fields(struct s *a) {
    struct s v;
    v.x = 1;
    v.y = 2;
    take(a);
    memcpy(a, &v, sizeof(v));
}

int elements(int *a, const int *b) {
    part(a + 1);
    memcpy(a, b, 16);
    return a[2];
}
```

```click
verifying "a_copy_over_a_partly_lost_object_writes_it_again.c";

extern void take(struct s* a) {
    consumes a->x;
    produces uninitialized(a->x);
}

extern void part(int32* a) {
    consumes a[0..2];
    produces uninitialized(a[0..2]);
}

void fields(struct s* a) {
    owns *a;
}

int32 elements(int32* a, const int32* b) {
    owns a[0..4];
    views b[0..4];
}
```

```expect
pass
```
