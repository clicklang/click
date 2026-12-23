# Addresses differ where lifetimes do not matter

A static object is allocated for the whole run, so no other object has its
address. An object's address is never zero, freed or not. A C comparison takes
two pointers whose objects are both alive, so distinct objects decide it.

```c filename=addresses_differ_where_lifetimes_do_not_matter.c
#include <stdlib.h>

int table[2];

int local_and_static(int n) {
    int cell[1];
    cell[0] = n;
    return (unsigned long)cell == (unsigned long)table;
}

int freed_and_zero(void) {
    int *block = malloc(4);
    if (block == 0) return 0;
    unsigned long before = (unsigned long)block;
    free(block);
    return before == 0ul;
}

int two_live_blocks(void) {
    int *first = malloc(4);
    if (first == 0) return 0;
    int *second = malloc(4);
    if (second == 0) { free(first); return 0; }
    int same = first == second;
    free(second);
    free(first);
    return same;
}
```

```click
verifying "addresses_differ_where_lifetimes_do_not_matter.c";

int32 local_and_static(int32 n) {
    ensures result == 0;
}

int32 freed_and_zero() {
    ensures result == 0;
}

int32 two_live_blocks() {
    ensures result == 0;
}
```

```expect
pass
```
