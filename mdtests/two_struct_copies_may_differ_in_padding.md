# Two struct copies may differ in padding

A struct assignment need not carry the source's padding across
(C11 6.2.6.1p6), so the same padding byte of the two objects
may differ, even where both held the same bytes before. The proof shows both
objects' padding written before the assignment, which says nothing about it after.

```c filename=copy.c
#include <string.h>

struct s { char c; int i; };
int same(struct s *to, struct s *from, const unsigned char *q) {
    memcpy((unsigned char *)(void *)to + 1, q, 3);
    memcpy((unsigned char *)(void *)from + 1, q, 3);
    *to = *from;
    return ((unsigned char *)(void *)to)[1] == ((unsigned char *)(void *)from)[1];
}
```

```click
import click::bytes;

verifying "copy.c";
int32 same(struct s* to, struct s* from, const uint8* q) {
    views q[0..3];
    owns *to;
    owns *from;
    ensures result == 1;
} by {
    have forall (k: uint64) { 0u64 <= k and k < 3u64 implies defined(q[k]) } by { close(); }
    step();
    apply(bytes::copied_bytes(to as (uint8*) + 1u64, at(statement(0).entry, q), 3u64));
    step();
    apply(bytes::copied_bytes(from as (uint8*) + 1u64, at(statement(1).entry, q), 3u64));
    have defined((from as (uint8*))[1]) by { close(); }
    have defined((from as (uint8*))[2]) by { close(); }
    have defined((from as (uint8*))[3]) by { close(); }
    have defined((to as (uint8*))[1]) by { close(); }
    have defined((to as (uint8*))[2]) by { close(); }
    have defined((to as (uint8*))[3]) by { close(); }
    step();
    step();
    close();
}
```

```expect
fail: read of uninitialized storage
```
