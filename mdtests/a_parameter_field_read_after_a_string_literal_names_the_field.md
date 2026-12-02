# A parameter's field read after a string literal names the field

`sizeof("")` gives the function storage for the literal, and its
initializing store writes only that literal's own object. A read of
`b->offset` is named at the last point that could change its bytes, so the
store leaves it at function entry and the goal is `old(b->offset)`, as
without the literal. The read names the field and its `size_t` type, not a
typed read at a raw address such as `*(&b[4] as (int64 *))`.

```c filename=a_parameter_field_read_after_a_string_literal_names_the_field.c
#include <stddef.h>

typedef struct {
    const unsigned char *content;
    size_t length;
    size_t offset;
} parse_buffer;

int peek(parse_buffer * const b) {
    size_t terminator = sizeof("");
    const unsigned char *p = b->content + b->offset;
    return p[0] + (int)terminator;
}
```

```click
verifying "a_parameter_field_read_after_a_string_literal_names_the_field.c";

int32 peek(parse_buffer * const b) {
    views b->content;
    views b->length;
    views b->offset;
    let content = b->content;
    let length = b->length;
    let offset = b->offset;
    requires offset < length;
    views content[0..length];
    ensures result == content[offset] + 1;
} by {
    step();
    have b->offset == 7u64 by { close(); }
}
```

```expect
fail: goal: old(b->offset) == 7u64
```
