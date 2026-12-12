# A field pointer plus an offset indexes as a pointer

`(b->content + b->offset)[0]`, an index of a pointer field moved by an
offset, is read as the byte at `b->content + b->offset`. Elaboration typed
such a step only when its left operand was a declared array, so the read
had no typed form. A loop condition with it, such as cJSON's
`buffer_at_offset(buffer)[0] <= 32`, stopped with "internal error:
elaboration could not type this C value". The left operand of a step may
be any pointer-valued base, as lowering reads it.

```c filename=a_field_pointer_plus_offset_indexes_as_a_pointer.c
typedef struct buf { const unsigned char *content; unsigned long length; unsigned long offset; } buf;
#define at_offset(b) ((b)->content + (b)->offset)
void skip(buf * const b) {
    while ((b->offset < b->length) && (at_offset(b)[0] <= 32)) {
        b->offset++;
    }
}
```

```click
verifying "a_field_pointer_plus_offset_indexes_as_a_pointer.c";

void skip(buf * const b) {
    owns b->offset;
    views b->content;
    views b->length;
    let content = b->content;
    let length = b->length;
    requires content != 0;
    requires b->offset <= length;
    views content[0..length];
    ensures b->offset <= length;
} by {
    have separate(memory(b->offset), memory(b->content) * memory(b->length) * memory(b->content[0..b->length])) by { close(); }
    loop {
        decreases b->length - b->offset;
        invariant b->offset <= b->length;
        otherwise {
            have b->offset >= b->length or (b->content + b->offset)[0] > 32 by { close(); }
        }
    }
}
```

```expect
pass
```
