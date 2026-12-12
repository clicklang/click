# A `size_t` pointer difference shows its `int64` conversion

`(size_t)(end - b->content)` converts the `ptrdiff_t` difference to
`size_t`. With operands built on different terms, the difference is the
`uint64` difference of the two addresses read as `int64`, so the stored
value converts that word from `int64` to `uint64`. The goal printed it as
`(end as uint64 - b->content as uint64) as uint64`, a conversion from
`uint64` that lowers to the subtraction alone. It now shows the `int64`
reading: `(... - ...) as int64 as uint64`. `end`, the read pointer plus a
`size_t` index, printed as `byte_offset(old(b->content), old(b->offset))`,
which does not parse: `byte_offset` takes only a constant byte count. It now
prints as `old(b->content) + old(b->offset)`.

```c filename=a_size_t_pointer_difference_shows_its_int64_conversion.c
#include <stddef.h>

typedef struct {
    const unsigned char *content;
    size_t length;
    size_t offset;
} parse_buffer;

unsigned char *get_buffer(void);

void consume(parse_buffer * const b) {
    const unsigned char *end = b->content + b->offset;
    unsigned char *out = get_buffer();
    *out = 0;
    b->offset = (size_t)(end - b->content);
}
```

```click
verifying "a_size_t_pointer_difference_shows_its_int64_conversion.c";
import click::separation;

extern uint8* get_buffer() {
    ensures result != 0;
    produces result[0..1];
}

void consume(parse_buffer * const b) {
    views b->content;
    views b->length;
    owns b->offset;
    requires b->offset < b->length;
    views b->content[0..b->length];
    ensures b->offset == 7;
} by {
    have 0u64 < b->length by { close(); }
    have b->offset <= b->length by { close(); }
    apply(separation::viewable_offset_nonnull(b->content, 0u64, b->length, 0u64));
    apply(separation::viewable_offset_nonnull(b->content, 0u64, b->length, b->offset));
    step_until(statement(2).entry);
    step();
    have separate(memory(out[0..1]), memory(b->content)) by { close(); }
    have separate(statement(2).footprint, memory(b->content)) by { close(); }
    have b->content == at(statement(2).entry, b->content) by {
        preserve(memory(b->content), statement(2));
    }
    step();
}
```

```expect
fail: left side evaluated to ((old(b->content) + old(b->offset)) as uint64 - at(statement(2).exit, b->content) as uint64) as int64 as uint64, right side evaluated to 7
```
