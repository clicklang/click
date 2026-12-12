# A fact over a pointer difference's index does not change the difference

cJSON's `parse_string` forms `input_end` as `(content + offset) + 1` and later
evaluates `input_end - content`. The difference's element index is
`offset as int64 + 1`. The proof first states facts over that same term. The
facts and the difference must name one read of `offset`: an owned 64-bit read
is one typed descriptor whichever code builds it first. Before that, the
fact's term held a reading of `offset` that the difference could not admit as
a program read, and evaluating it reported an internal error during lowering.
The difference now evaluates with its definedness conditions: content is not
null, and the index stays within the 64-bit range.

```c filename=difference.c
typedef struct
{
    const unsigned char *content;
    unsigned long length;
    unsigned long offset;
} parse_buffer;
#define buffer_at_offset(buffer) ((buffer)->content + (buffer)->offset)
int f(parse_buffer * const input_buffer)
{
    const unsigned char *input_end = buffer_at_offset(input_buffer) + 1;
    return (unsigned long)(input_end - input_buffer->content) < input_buffer->length;
}
```

```click
verifying "difference.c";

int32 f(parse_buffer * const input_buffer) {
    views input_buffer->content;
    views input_buffer->offset;
    views input_buffer->length;
    let content = input_buffer->content;
    requires content != 0;
    requires input_buffer->offset < 100u64;
    views content[0..200];
    ensures true;
} by {
    step(); step();
    have to_integer(input_buffer->offset) + 1 <= 9223372036854775807 by { close(); }
    have to_integer(input_buffer->offset) <= 9223372036854775807 by { close(); }
    have -9223372036854775808 <= to_integer(input_buffer->offset) by { close(); }
    have to_integer(input_buffer->offset as int64) == to_integer(input_buffer->offset) by { close(); }
    have defined(input_buffer->offset as int64 + 1i64) by { close(); }
    have to_integer(input_buffer->offset as int64 + 1i64) == to_integer(input_buffer->offset) + 1 by { close(); }
    have defined(program::input_end - input_buffer->content) by { close(); }
}
```

```expect
pass
```
