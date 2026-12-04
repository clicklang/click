# A branch join after a field store beside a viewed pointer field

One arm decrements the owned `offset` field; the struct's `content` pointer
field and `length` are only viewed. The join forgets `offset` and keeps the
viewed fields without asking for a separation proof at the split. This is
the shape of cJSON's `buffer_skip_whitespace` tail, where the join once
required a separation stated over an untyped byte range that no written
proposition lowered to.

```c filename=a_branch_join_after_a_field_store_beside_a_viewed_pointer_field.c
#include <stddef.h>
typedef struct {
    const unsigned char *content;
    size_t length;
    size_t offset;
} parse_buffer;

void back_up(parse_buffer * const buffer) {
    if (buffer->offset == buffer->length) {
        buffer->offset--;
    }
}
```

```click
verifying "a_branch_join_after_a_field_store_beside_a_viewed_pointer_field.c";
void back_up(parse_buffer * const buffer) {
    owns buffer->offset;
    views buffer->content;
    views buffer->length;
    requires buffer != 0;
    requires 1u64 <= buffer->length;
    requires buffer->offset <= buffer->length;
    ensures buffer->length == old(buffer->length);
} by {
    branch {
        true => { step(); }
        false => {}
    }
}
```

```expect
pass
```
