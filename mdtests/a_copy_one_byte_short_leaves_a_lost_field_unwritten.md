# a copy one byte short leaves a lost field unwritten

`take` hands back `a->y` unwritten, and the copy does not reach its last byte.

```c filename=a_copy_one_byte_short_leaves_a_lost_field_unwritten.c
#include <string.h>
struct s { int x; int y; };
void take(struct s *a);

void f(struct s *a) {
    struct s v;
    v.x = 1;
    v.y = 2;
    take(a);
    memcpy(a, &v, 7);
}
```

```click
verifying "a_copy_one_byte_short_leaves_a_lost_field_unwritten.c";

extern void take(struct s* a) {
    consumes a->y;
    produces uninitialized(a->y);
}

void f(struct s* a) {
    owns *a;
}
```

```expect
fail: has not initialized every byte of it
```
