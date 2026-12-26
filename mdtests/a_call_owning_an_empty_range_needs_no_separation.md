# A call owning an empty range needs no separation

`memset` of no bytes owns and writes an empty range of `slots`. Nothing says
where `slots` points, but an empty range shares no byte with memory the caller
owns, such as `*used` or `left`, or only views, such as `*total`.

```c filename=clear.c
#include <string.h>
void clear(int **slots, unsigned long *used, unsigned long count) {
    unsigned long left = count;
    memset(slots, 0, left * 8);
    *used = left;
}

unsigned long clear_beside_a_view(int **slots, const unsigned long *total,
                                  unsigned long count) {
    memset(slots, 0, count * 8);
    return *total;
}
```

```click
verifying "clear.c";
void clear(int32** slots, uint64* used, uint64 count) {
    requires slots != 0;
    requires count == 0u64;
    owns used[0];
    ensures used[0] == 0u64;
}

uint64 clear_beside_a_view(int32** slots, const uint64* total, uint64 count) {
    requires slots != 0;
    requires count == 0u64;
    views total[0];
    ensures result == old(total[0]);
}
```

```expect
pass
```
