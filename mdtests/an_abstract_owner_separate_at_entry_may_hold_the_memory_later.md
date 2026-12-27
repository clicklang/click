# An abstract owner separate at entry may hold the memory later

The caller starts with `box(c)` beside `a`, so the two are separate then.
`push` moves `a` into the box, and `bump`, given the box, writes 7 there. The
separation the entry shows says nothing about what the box holds by the time
of `bump`, so it cannot show that `bump` misses `a`.

```c filename=an_abstract_owner_separate_at_entry_may_hold_the_memory_later.c
void push(int *c, int *p);
void pop(int *c, int *p);
void bump(int *c, int *p) { pop(c, p); *p = 7; push(c, p); }
int go(int *c, int *a) { push(c, a); bump(c, a); pop(c, a); return *a; }
```

```click
verifying "an_abstract_owner_separate_at_entry_may_hold_the_memory_later.c";
resource cell(p: int32*) { owns *p; }
abstract resource box(c: int32*);
extern void push(int32* c, int32* p) { owns box(c); moves_in cell(p); }
extern void pop(int32* c, int32* p) { owns box(c); moves_out cell(p); }
void bump(int32* c, int32* p) { owns box(c); } by {
    step();
    unfold(cell(p));
    step();
    fold(cell(p));
    step();
    step_until(function.exit);
    close();
}
int32 go(int32* c, int32* a) {
    owns box(c);
    owns *a;
    requires *a == 5;
    ensures result == 5;
} by {
    fold(cell(a));
    step();
    step();
    step();
    unfold(cell(a));
    have separate(box(c), memory(a[0])) by { close(); }
    have separate(region(1).footprint, memory(a[0])) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(region(1).footprint, memory(a[0]))`
```
