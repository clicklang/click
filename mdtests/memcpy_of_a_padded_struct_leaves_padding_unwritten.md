# `memcpy` of a padded struct leaves padding unwritten

The copy replaces the 3 written before it by an unwritten byte of `*q`, also
for a reader that names the destination `o`.

```c filename=memcpy_of_a_padded_struct_leaves_padding_unwritten.c
#include <string.h>

struct s {
    char tag;
    int value;
};

int f(struct s *p, struct s *q, struct s *o) {
    ((unsigned char *)(void *)o)[1] = 3;
    memcpy(p, q, sizeof(struct s));
    return ((unsigned char *)(void *)o)[1];
}
```

```click
verifying "memcpy_of_a_padded_struct_leaves_padding_unwritten.c";

int32 f(struct s* p, struct s* q, struct s* o) {
    requires o == p;
    owns *p;
    views *q;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
