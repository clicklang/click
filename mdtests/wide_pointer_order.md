# Pointer order preserves wide offsets and mixed-width cursor advances

A displacement of 2^32 bytes would disappear in a 32-bit comparison.
The second function advances a loaded cursor by a byte count after
adding a wide offset, as in the cJSON escape loop.

```c filename=wide.c
int beyond(const unsigned char *p, unsigned long i) {
    return p + i > p;
}

struct buf { const unsigned char *p; unsigned long i; };
int before_end(struct buf *b, unsigned char n) {
    const unsigned char *cur = b->p + b->i + 1;
    const unsigned char *end = cur + 6;
    cur += n;
    return cur < end;
}
```

```click
verifying "wide.c";
import click::integer;

int beyond(const uint8* p, uint64 i) {
    views p[0u64..4294967297u64];
    requires i == 4294967296u64;
    requires address(p) == 16u64;
    requires p != 0;
    ensures result == 1;
} by {
    apply(integer::uint8_pointer_add_address_uint64(p, i));
    have address(p + i) == 4294967312u64 by { close(); }
    have address(p) < address(p + i) by { close(); }
    step();
}

int before_end(struct buf* b, uint8 n) {
    views b->p;
    views b->i;
    views b->p[0u64..8u64];
    requires b->p != 0;
    requires b->i == 0u64;
    requires n == 6u8;
    ensures result == 0;
} by {
    step_until(statement(3).entry);
    have program::cur == program::end by { close(); }
    have not (address(program::cur) < address(program::end)) by { close(); }
    step();
}
```

```expect
pass
```
