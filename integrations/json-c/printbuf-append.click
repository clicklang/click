verifying "printbuf.c";
import click::separation;

// The buffer beside `p->bpos`, whose first `used` bytes are taken. Its bytes
// may be unwritten.
resource printbuf_storage(p: struct printbuf *, used: int32) {
    owns p->buf;
    owns p->size;
    fact p->buf != 0;
    fact 0 < p->size;
    fact used <= p->size;
    owns allocation(p->buf, p->size);
    owns uninitialized(p->buf[0..p->size]);
}

// What `printbuf_extend` leaves: everything it was given and, when it
// returns 0, room for `min_size` bytes.
resource extended_printbuf(p: struct printbuf *, status: int32, min_size: int32, used: int32) {
    owns p->buf;
    owns p->size;
    fact p->buf != 0;
    fact 0 < p->size;
    fact used <= p->size;
    fact status == 0 implies min_size <= p->size;
    owns allocation(p->buf, p->size);
    owns uninitialized(p->buf[0..p->size]);
}

int32 printbuf_extend(struct printbuf *p, int32 min_size) {
    requires p != 0;
    requires 0 <= min_size and min_size <= 2147483639;
    requires 0 <= p->bpos and p->bpos < 2147483647;
    views p->bpos;
    consumes printbuf_storage(p, p->bpos + 1);
    produces extended_printbuf(p, result, min_size, p->bpos + 1);
    ensures result == 0 or result == -1;
} by {
    unfold(printbuf_storage(p, p->bpos + 1));
    have separate(memory(p->buf[0..p->size]), memory(p->bpos));
    step();
    step();
    if p->size >= min_size {
        step_until(function.exit);
        fold(extended_printbuf(p, 0, min_size, p->bpos + 1));
        close();
    } else {
        step();
        step();
        if p->size > 1073741823 {
            step();
            step();
            step();
            step();
            step();
            step();
            if t != 0 {
                step_until(function.exit);
                fold(extended_printbuf(p, 0, min_size, p->bpos + 1));
                close();
            } else {
                step_until(function.exit);
                fold(extended_printbuf(p, -1, min_size, p->bpos + 1));
                close();
            }
        } else {
            step();
            step();
            step();
            step();
            branch {
                true => {
                    finish();
                    step();
                    step();
                    step();
                    if t != 0 {
                        step_until(function.exit);
                        fold(extended_printbuf(p, 0, min_size, p->bpos + 1));
                        close();
                    } else {
                        step_until(function.exit);
                        fold(extended_printbuf(p, -1, min_size, p->bpos + 1));
                        close();
                    }
                }
                false => {
                    finish();
                    step();
                    step();
                    if t != 0 {
                        step_until(function.exit);
                        fold(extended_printbuf(p, 0, min_size, p->bpos + 1));
                        close();
                    } else {
                        step_until(function.exit);
                        fold(extended_printbuf(p, -1, min_size, p->bpos + 1));
                        close();
                    }
                }
            }
        }
    }
}

int32 printbuf_memappend(struct printbuf *p, const char *buf, int32 size) {
    requires p != 0;
    requires buf != 0;
    requires 0 <= size;
    requires 0 <= p->bpos and p->bpos < 2147483647;
    requires to_integer(p->bpos) + to_integer(size) <= 2147483638;
    owns p->bpos;
    consumes printbuf_storage(p, p->bpos + 1);
    produces printbuf_storage(p, p->bpos + 1);
    views buf[0..size];
    ensures result == size or result == -1;
    ensures result != -1 implies p->bpos == old(p->bpos) + size;
    ensures result == -1 implies p->bpos == old(p->bpos);
} by {
    have size <= to_integer((2147483647 as int32) - p->bpos - 1);
    have defined(p->bpos + size);
    have defined(p->bpos + size + 1);
    unfold(printbuf_storage(p, p->bpos + 1));
    step();
    step();
    if p->size <= to_integer(p->bpos + size + 1) {
        step();
        fold(printbuf_storage(p, p->bpos + 1));
        have separate(printbuf_storage(p, p->bpos + 1), memory(p->bpos));
        step();
        have p->bpos == old(p->bpos);
        have defined(p->bpos);
        branch {
            true => {
                finish();
                unfold(extended_printbuf(p, statement(1).statement(0).call(printbuf_extend, 0).result, p->bpos + size + 1, p->bpos + 1));
                step_until(function.exit);
                fold(printbuf_storage(p, p->bpos + 1));
                close();
            }
            false => {
                finish();
                have statement(1).statement(0).call(printbuf_extend, 0).result == 0;
                unfold(extended_printbuf(p, statement(1).statement(0).call(printbuf_extend, 0).result, p->bpos + size + 1, p->bpos + 1));
                have 0 <= p->bpos;
                have p->bpos < p->size;
                have to_integer(size as uint64) <= to_integer((p->size as uint64) - (p->bpos as uint64));
                have viewable(memory(p->buf[0..p->size])) by { observe(p->buf[0..p->size]); }
                apply(separation::contains_element(p->buf, 0, p->size, p->bpos));
                have viewable(memory(p->buf[p->bpos])) by {
                    apply(separation::viewable_restrict(memory(p->buf[0..p->size]), memory(p->buf[p->bpos])));
                }
                have viewable(memory((&p->buf[p->bpos])[0u64..1u64])) by {
                    apply(separation::viewable_restrict(memory(p->buf[p->bpos]), memory((&p->buf[p->bpos])[0u64..1u64])));
                }
                apply(separation::viewable_offset_nonnull(&p->buf[p->bpos], 0u64, 1u64, 0u64));
                have separate(memory(p->buf[0..p->size]), memory(buf[0..size]));
                have separate(memory((p->buf + p->bpos)[0u64..(size as uint64)]), memory(buf[0..size]));
                step();
                step();
                have p->bpos == old(p->bpos) + size;
                have 0 <= p->bpos;
                have p->bpos < p->size;
                step_until(function.exit);
                fold(printbuf_storage(p, p->bpos + 1));
                close();
            }
        }
    } else {
        have 0 <= p->bpos;
        have p->bpos < p->size;
        have to_integer(size as uint64) <= to_integer((p->size as uint64) - (p->bpos as uint64));
        have viewable(memory(p->buf[0..p->size])) by { observe(p->buf[0..p->size]); }
        apply(separation::contains_element(p->buf, 0, p->size, p->bpos));
        have viewable(memory(p->buf[p->bpos])) by {
            apply(separation::viewable_restrict(memory(p->buf[0..p->size]), memory(p->buf[p->bpos])));
        }
        have viewable(memory((&p->buf[p->bpos])[0u64..1u64])) by {
            apply(separation::viewable_restrict(memory(p->buf[p->bpos]), memory((&p->buf[p->bpos])[0u64..1u64])));
        }
        apply(separation::viewable_offset_nonnull(&p->buf[p->bpos], 0u64, 1u64, 0u64));
        have separate(memory(p->buf[0..p->size]), memory(buf[0..size]));
        have separate(memory((p->buf + p->bpos)[0u64..(size as uint64)]), memory(buf[0..size]));
        step();
        step();
        step();
        step();
        have p->bpos == old(p->bpos) + size;
        have 0 <= p->bpos;
        have p->bpos < p->size;
        step_until(function.exit);
        fold(printbuf_storage(p, p->bpos + 1));
        close();
    }
}
