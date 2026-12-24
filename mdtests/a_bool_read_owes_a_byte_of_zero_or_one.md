# A `_Bool` read owes that its byte is 0 or 1

Any other byte is no value of the type (C23 6.2.6.1p5), so a compiled read
may use it as it stands. A clause for a whole object, a `_Bool` field or a
`_Bool` global carries the fact: a caller proves it, and an owned object is
returned with it. A `_Bool` this function stored needs no fact. The
elements of an array are left to the contract, which states the fact for the
ones its function reads. A loop that owns the object keeps the fact, and one
that owns only another field leaves it alone.

```c filename=flags.c
struct flags { _Bool on; int count; };
struct pair { struct flags first; struct flags rest[2]; };
struct row { _Bool cells[4]; };

_Bool ready;

int fill(unsigned char *c) { *c = 255; return 0; }

int read_viewed(struct flags *p) { return p->on; }

int read_nested(struct pair *p) { return p->first.on + p->rest[1].on; }

int read_ready(void) { return ready; }

int store(struct flags *p, int n) { p->on = n; return 0; }

int store_then_read(struct flags *p, int n) { store(p, n); return p->on; }

int copy(struct flags *p) { struct flags q = *p; return q.on; }

int copy_bytes(struct flags *p) {
    fill((unsigned char *)&p->on);
    struct flags q = *p;
    p->on = 0;
    return q.count;
}

int read_cell(struct row *r, int i) { return r->cells[i]; }

int store_in_loop(struct flags *p, int n) {
    for (int i = 0; i < n; i++) { p->on = i; }
    return p->on;
}

int count_in_loop(struct flags *p, int n) {
    for (int i = 0; i < n; i++) { p->count = i; }
    return p->on;
}

int store_without_clause(struct flags *p, int n) {
    for (int i = 0; i < n; i++) { p->on = i; }
    return p->on;
}
```

```click
verifying "flags.c";

int32 fill(uint8* c) {
    owns c[0..1];
    ensures result == 0;
}

int32 read_viewed(struct flags* p) {
    views *p;
    ensures result == 0 or result == 1;
}

int32 read_nested(struct pair* p) {
    requires ((&p->rest[1].on) as (uint8*))[0] <= 1u8;
    views *p;
    ensures 0 <= result and result <= 2;
}

int32 read_ready() {
    views ready;
    ensures result == 0 or result == 1;
}

int32 store(struct flags* p, int32 n) {
    owns *p;
    ensures result == 0;
}

int32 store_then_read(struct flags* p, int32 n) {
    owns *p;
    ensures result == 0 or result == 1;
}

int32 copy(struct flags* p) {
    views *p;
    ensures result == 0 or result == 1;
}

int32 copy_bytes(struct flags* p) {
    owns *p;
    ensures result == old(p->count);
}

int32 read_cell(struct row* r, int32 i) {
    requires 0 <= i and i < 4;
    requires (r as (uint8*))[i] <= 1u8;
    views *r;
    ensures result == 0 or result == 1;
}

int32 store_in_loop(struct flags* p, int32 n) {
    requires 0 <= n;
    owns *p;
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        owns *p;
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}

int32 count_in_loop(struct flags* p, int32 n) {
    requires 0 <= n;
    owns *p;
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        owns p->count;
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}

int32 store_without_clause(struct flags* p, int32 n) {
    requires 0 <= n;
    owns *p;
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= n
            and ((&p->on) as (uint8*))[0] <= 1u8;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
