# A struct assignment keeps padding shown written by a copy

C leaves the padding of `*to` unspecified after `*to = *from`: each byte is one of
the two structs' own. It is written when both are, whether a store or a stated
`defined` fact shows it.

```c filename=t.c
#include <string.h>
struct s { char c; int i; };
int to_shown(struct s *to, struct s *from, const unsigned char *q) {
    unsigned char *a = (unsigned char *)(void *)from;
    a[1] = 1; a[2] = 1; a[3] = 1;
    memcpy((unsigned char *)(void *)to + 1, q, 3);
    *to = *from;
    return ((unsigned char *)(void *)to)[1] <= 255;
}
int from_shown(struct s *to, struct s *from, const unsigned char *q) {
    unsigned char *a = (unsigned char *)(void *)to;
    a[1] = 1; a[2] = 1; a[3] = 1;
    memcpy((unsigned char *)(void *)from + 1, q, 3);
    *to = *from;
    return ((unsigned char *)(void *)to)[1] <= 255;
}
```

```click
import click::bytes;

verifying "t.c";

int32 to_shown(struct s* to, struct s* from, const uint8* q) {
    views q[0..3];
    owns *to;
    owns *from;
    ensures result == 1;
} by {
    have forall (k: uint64) { 0u64 <= k and k < 3u64 implies defined(q[k]) } by { close(); }
    step_until(call(memcpy, 0).entry);
    step();
    apply(bytes::copied_bytes(to as (uint8*) + 1u64, at(call(memcpy, 0).entry, q), 3u64));
    have defined((to as (uint8*))[1]) by { close(); }
    have defined((to as (uint8*))[2]) by { close(); }
    have defined((to as (uint8*))[3]) by { close(); }
    step_until(function.exit);
    close();
}

int32 from_shown(struct s* to, struct s* from, const uint8* q) {
    views q[0..3];
    owns *to;
    owns *from;
    ensures result == 1;
} by {
    have forall (k: uint64) { 0u64 <= k and k < 3u64 implies defined(q[k]) } by { close(); }
    step_until(call(memcpy, 0).entry);
    step();
    apply(bytes::copied_bytes(from as (uint8*) + 1u64, at(call(memcpy, 0).entry, q), 3u64));
    have defined((from as (uint8*))[1]) by { close(); }
    have defined((from as (uint8*))[2]) by { close(); }
    have defined((from as (uint8*))[3]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
