# A pointer difference whose index a fact shares reports an internal error

cJSON's `parse_string` forms `input_end` as `(content + offset) + 1` and later
evaluates `input_end - content`. The difference's element index is
`offset as int64 + 1`. Once a proof states a fact over that same term, the
kernel's shared term for it holds a reading of `offset` that the difference
cannot admit as a program read, so evaluating the difference fails. Without
the fact it verifies. The failure depends on which code built the shared
term first: a kernel defect, left for the `OldMachineTerm` migration
(`roadmap/kernel-term-split.md`).

This fixture pins the report, not the defect. Click must say that it hit an
internal error, during lowering, in evaluating a pointer difference; not a
program "type mismatch". When the term-sharing defect is fixed this fixture
passes: change its expectation to `pass` and keep it as that fix's
regression.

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
fail: internal error during kernel lowering
```
