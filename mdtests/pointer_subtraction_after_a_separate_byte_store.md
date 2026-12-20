# A separate byte store preserves the buffer pointer used in a subtraction

The buffer contains a pointer and two `size_t` fields. Their full-sized
slots form one contiguous view. The byte `get_buffer` produces is separate
from that view, so `*out = 0` preserves the pointer used to form `end`.
Click can establish `same_allocation(end, b->content)` without an explicit
frame proof. The subtraction still needs this fact (C11 6.5.6p9).

```c filename=an_undecided_pointer_subtraction_owes_same_allocation.c
#include <stddef.h>

typedef struct {
    const unsigned char *content;
    size_t length;
    size_t offset;
} parse_buffer;

unsigned char *get_buffer(void);

size_t consumed(parse_buffer * const b) {
    const unsigned char *end = b->content + b->offset;
    unsigned char *out = get_buffer();
    *out = 0;
    return (size_t)(end - b->content);
}
```

```click
verifying "an_undecided_pointer_subtraction_owes_same_allocation.c";

extern uint8* get_buffer() {
    ensures result != 0;
    produces result[0..1];
}

uint64 consumed(parse_buffer * const b) {
    views b->content;
    views b->length;
    views b->offset;
    requires b->offset < b->length;
    views b->content[0..b->length];
    ensures true;
}
```

```expect
pass
```
