# An owner a call returned a piece of covers a uint64 view

The first call returns `o[5]` from the middle of the owner. The pieces join over
`o`, where the owner starts, so the view that `last` takes and the bytes that
`memmove` moves are inside it.

```c filename=an_owner_a_call_returned_a_piece_of_covers_a_uint64_view.c
#include <string.h>

void touch(unsigned char *p);
void last(const unsigned char *p);

void view_after_a_call(unsigned char *o) {
    touch(o + 5);
    last(o);
}

void move_after_a_call(unsigned char *o) {
    touch(o + 5);
    memmove(o, o + 1, 9);
}
```

```click
verifying "an_owner_a_call_returned_a_piece_of_covers_a_uint64_view.c";

extern void touch(uint8* p) { owns *p; }
extern void last(const uint8* p) { views p[9u64..10u64]; }

void view_after_a_call(uint8* o) {
    owns o[0..10];
}

void move_after_a_call(uint8* o) {
    owns o[0..10];
} by {
    step();
    step(memmove, { before: 0u64, after: 1u64 });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
