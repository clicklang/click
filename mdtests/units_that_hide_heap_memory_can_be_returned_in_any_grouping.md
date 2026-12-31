# units that hide heap memory can be returned in any grouping

The boxes come from calls and from a parent, and one of two is lent to a call.
They go back as one counted clause or as several.

```c filename=units_that_hide_heap_memory_can_be_returned_in_any_grouping.c
void put(int *p);
void lend(void);

void put_three(int *a, int *b, int *c) {
    put(a);
    put(b);
    put(c);
}

void add(int *a) {
    put(a);
}

void lend_one(void) {
    lend();
}

void unpack(void) {}
```

```click
verifying "units_that_hide_heap_memory_can_be_returned_in_any_grouping.c";

resource blk(p: int32*) {
    owns allocation(p, 4);
    owns *p;
}

resource box(k: int32) {
    let q: int32* where 0 == 0;
    owns blk(q);
}

resource two(k: int32) {
    owns box(k);
    owns box(k);
}

extern void put(int32* p) {
    consumes allocation(p, 4);
    consumes *p;
    produces box(0);
}

extern void lend() {
    owns box(0);
}

void put_three(int32* a, int32* b, int32* c) {
    consumes allocation(a, 4);
    consumes *a;
    consumes allocation(b, 4);
    consumes *b;
    consumes allocation(c, 4);
    consumes *c;
    produces box(0);
    produces 2 of box(0);
}

void add(int32* a) {
    consumes allocation(a, 4);
    consumes *a;
    consumes 2 of box(0);
    produces 3 of box(0);
}

void lend_one() {
    owns 2 of box(0);
}

void unpack() {
    consumes two(0);
    produces 2 of box(0);
} by {
    unfold(two(0));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
