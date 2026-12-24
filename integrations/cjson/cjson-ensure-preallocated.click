verifying "cJSON.c";
import click::integer;
import click::separation;

uint8* ensure(printbuffer* const p, uint64 needed) {
    views p->buffer;
    views p->length;
    views p->offset;
    views p->noalloc;
    requires p != 0;
    requires p->buffer != 0;
    requires p->noalloc != 0;
    requires p->length <= 9223372036854775807u64;
    requires p->length == 0u64 implies p->offset == 0u64;
    owns uninitialized(p->buffer[0u64..p->length]);
    ensures p->offset < p->length and old(needed) <= 2147483647u64 and
        to_integer(old(needed)) + to_integer(p->offset) < to_integer(p->length)
        implies result != 0 and result == p->buffer + p->offset;
    ensures p->offset >= p->length implies result == 0;
    ensures old(needed) > 2147483647u64 implies result == 0;
    ensures to_integer(old(needed)) + to_integer(p->offset) >= to_integer(p->length)
        implies result == 0;
} by {
    if p->length == 0u64 {
        have p->offset == 0u64 by { close(); }
        if needed > 2147483647u64 {
            step_until(function.exit);
        } else {
            apply(integer::uint64_add_to_integer(needed, 1u64));
            have needed + 1u64 > 0u64 by { close(); }
            step_until(function.exit);
        }
    } else {
        if p->offset >= p->length {
            step_until(function.exit);
        } else {
            if needed > 2147483647u64 {
                step_until(function.exit);
            } else {
                apply(integer::uint64_add_to_integer(p->offset, 1u64));
                apply(integer::uint64_add_to_integer(needed, p->offset + 1u64));
                if to_integer(needed) + to_integer(p->offset) < to_integer(p->length) {
                    have viewable(memory(p->buffer[0u64..p->length])) by { observe(p->buffer[0u64..p->length]); }
                    apply(separation::viewable_offset_nonnull(p->buffer, 0u64, p->length, p->offset));
                    have to_integer(needed + (p->offset + 1u64)) <= to_integer(p->length) by { close(); }
                    have needed + (p->offset + 1u64) <= p->length by { close(); }
                    step_until(function.exit);
                } else {
                    have to_integer(needed + (p->offset + 1u64)) > to_integer(p->length) by { close(); }
                    have needed + (p->offset + 1u64) > p->length by { close(); }
                    step_until(function.exit);
                }
            }
        }
    }
}
