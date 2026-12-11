# A raised `size_t` pointer difference lowers to the stored value

The stored value of `b->offset = (size_t)(end - b->content)` is written
back exactly as the printer raises it: the read pointer plus its index and
both conversions
(`a_size_t_pointer_difference_shows_its_int64_conversion.md`). `rewrite`
uses only an exact available fact, so it accepts the equality only when the
written form lowers to the same term the store produced.

```c filename=a_raised_size_t_pointer_difference_lowers_to_the_stored_value.c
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
verifying "a_raised_size_t_pointer_difference_lowers_to_the_stored_value.c";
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
    ensures true;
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
    have b->offset == ((old(b->content) + old(b->offset)) as uint64 - at(statement(2).exit, b->content) as uint64) as int64 as uint64 by {
        rewrite(b->offset, ((old(b->content) + old(b->offset)) as uint64 - at(statement(2).exit, b->content) as uint64) as int64 as uint64);
        close();
    }
}
```

```expect
pass
```
