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
import click::bytes;

verifying "an_owner_a_call_returned_a_piece_of_covers_a_uint64_view.c";

extern void touch(uint8* p) { owns *p; ensures defined(p[0]); }
extern void last(const uint8* p) { views p[9u64..10u64]; }

void view_after_a_call(uint8* o) {
    owns o[0..10];
}

void move_after_a_call(uint8* o) {
    owns o[0..10];
} by {
    step();
    have defined(o[1]) by { close(); }
    have defined(o[2]) by { close(); }
    have defined(o[3]) by { close(); }
    have defined(o[4]) by { close(); }
    have defined(o[5]) by { close(); }
    have defined(o[6]) by { close(); }
    have defined(o[7]) by { close(); }
    have defined(o[8]) by { close(); }
    have defined(o[9]) by { close(); }
    step(memmove, { before: 0u64, after: 1u64 });
    apply(bytes::copied_bytes(o, at(call(memmove, 0).entry, o + 1), 9u64));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
