# A resource around an abstract owner may hold the memory later

As in `an_abstract_owner_separate_at_entry_may_hold_the_memory_later.md`, but
`bump` is given `wrap(c)`, which owns the box. `result` is 7.

```c filename=a_resource_around_an_abstract_owner_may_hold_the_memory_later.c
void push(int *c, int *p);
void pop(int *c, int *p);
void bump(int *c, int *p) { pop(c, p); *p = 7; push(c, p); }
int go(int *c, int *a) { push(c, a); bump(c, a); pop(c, a); return *a; }
```

```click
verifying "a_resource_around_an_abstract_owner_may_hold_the_memory_later.c";
resource cell(p: int32*) { owns *p; }
abstract resource box(c: int32*);
resource wrap(c: int32*) { owns box(c); }
extern void push(int32* c, int32* p) { owns box(c); moves_in cell(p); }
extern void pop(int32* c, int32* p) { owns box(c); moves_out cell(p); }
void bump(int32* c, int32* p) { owns wrap(c); } by {
    unfold(wrap(c));
    step();
    unfold(cell(p));
    step();
    fold(cell(p));
    step();
    fold(wrap(c));
    step_until(function.exit);
    close();
}
int32 go(int32* c, int32* a) {
    owns wrap(c);
    owns *a;
    requires *a == 5;
    ensures result == 5;
} by {
    fold(cell(a));
    unfold(wrap(c));
    step();
    fold(wrap(c));
    step();
    unfold(wrap(c));
    step();
    fold(wrap(c));
    unfold(cell(a));
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 5` failed
```
