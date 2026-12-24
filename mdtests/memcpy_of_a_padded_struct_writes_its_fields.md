# `memcpy` of a padded struct writes its fields

`views *q` claims no padding, and a copy may carry unwritten bytes. The fields
are written, so they can be read.

```c filename=memcpy_of_a_padded_struct_writes_its_fields.c
#include <string.h>

struct s {
    char tag;
    int value;
};

int f(struct s *p, struct s *q) {
    memcpy(p, q, sizeof(struct s));
    return p->value;
}
```

```click
verifying "memcpy_of_a_padded_struct_writes_its_fields.c";

int32 f(struct s* p, struct s* q) {
    owns *p;
    views *q;
    ensures result == result;
}
```

```expect
pass
```
