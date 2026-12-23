# Addresses inside live objects differ

Objects allocated at the same time share no byte, so an address inside one is
neither zero nor an address inside another. The offsets must be constants
inside objects of known size. The last four functions compare nothing in C, so
only the clause's own lowering decides them. One past the end can be the next object's start:
`mdtests/a_one_past_address_may_be_another_objects_address.md`.

```c filename=addresses_inside_live_objects_differ.c
#include <stdlib.h>

int a[4];
int b[4];

struct pair { int x; int y; };

int element_and_zero(void) { return (unsigned long)&a[1] == 0; }

int element_and_start(void) { return (unsigned long)&a[1] == (unsigned long)&b[0]; }

int clause_element_and_zero(void) { return 0; }

int clause_element_and_start(void) { return 0; }

int clause_elements(void) { return 0; }

int clause_element_and_null(void) { return 0; }

int field_and_zero(void) {
    struct pair pair;
    pair.x = 0;
    pair.y = 0;
    return (unsigned long)&pair.y == 0;
}

int two_locals(void) {
    int x[2];
    int y[2];
    x[0] = 0;
    y[0] = 0;
    return (unsigned long)&x[1] == (unsigned long)&y[1];
}

int two_live_blocks(void) {
    int *p = malloc(8);
    if (p == 0) return 0;
    int *q = malloc(8);
    if (q == 0) { free(p); return 0; }
    int same = (unsigned long)(p + 1) == (unsigned long)(q + 1);
    free(q);
    free(p);
    return same;
}
```

```click
verifying "addresses_inside_live_objects_differ.c";

int32 element_and_zero() { ensures result == 0; }

int32 element_and_start() { ensures result == 0; }

int32 clause_element_and_zero() { ensures address(&a[1]) != 0u64; }

int32 clause_element_and_start() { ensures address(&a[1]) != address(&b[0]); }

int32 clause_elements() { ensures &a[1] != &b[1]; }

int32 clause_element_and_null() { ensures &a[1] != 0; }

int32 field_and_zero() { ensures result == 0; }

int32 two_locals() { ensures result == 0; }

int32 two_live_blocks() { ensures result == 0; }
```

```expect
pass
```
