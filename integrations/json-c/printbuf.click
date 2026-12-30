verifying "printbuf.c";
import click::separation;

resource owned_printbuf(p: struct printbuf *) {
    if p != 0 {
        owns allocation(p, sizeof(struct printbuf));
        owns *p;
        fact 0 < p->size;
        owns allocation(p->buf, p->size as uint64);
        owns p->buf[0u64..(p->size as uint64)];
    }
}

void printbuf_reset(struct printbuf *p) {
    requires p != 0;
    views p->buf;
    owns p->bpos;
    views p->size;
    requires 0 < p->size;
    owns uninitialized(p->buf[0u64..(p->size as uint64)]);
    ensures p->bpos == 0;
    ensures p->buf[0] == '\0';
    ensures p->size == old(p->size);
    ensures p->buf == old(p->buf);
} by {
    have 0u64 < (p->size as uint64) by { close(); }
    apply(separation::contains_refl(memory(p->bpos)));
    apply(separation::contains_refl(memory(p->size)));
    apply(separation::contains_element(p->buf, 0u64, p->size as uint64, 0u64));
    apply(separation::separate_restrict(
        memory(p->bpos),
        memory(p->buf[0u64..(p->size as uint64)]),
        memory(p->bpos),
        memory(p->buf[0u64])
    ));
    apply(separation::separate_restrict(
        memory(p->buf[0u64..(p->size as uint64)]),
        memory(p->size),
        memory(p->buf[0u64]),
        memory(p->size)
    ));
    step();
    have separate(statement(0).footprint, memory(p->size)) by { close(); }
    have p->size == old(p->size) by { close(); }
    step();
    have p->buf == old(p->buf) by { close(); }
    have separate(memory(p->bpos), memory(p->buf[0u64])) by { close(); }
    have separate(statement(1).footprint, memory(p->buf[0u64])) by {
        deduce(separate(memory(p->bpos), memory(p->buf[0u64])));
    }
    have p->buf[0] == at(statement(1).entry, p->buf[0]) by { close(); }
    have separate(statement(1).footprint, memory(p->size)) by { close(); }
    have p->size == at(statement(1).entry, p->size) by { close(); }
    step();
    close();
}

void printbuf_free(struct printbuf *p) {
    consumes owned_printbuf(p);
} by {
    if p != 0 {
        unfold(owned_printbuf(p));
        step_until(function.exit);
    } else {
        unfold(owned_printbuf(p));
        step_until(function.exit);
    }
}
