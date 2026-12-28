# A call does not show a member address past the held elements

`field(q + i)` owes `defined(&(q + i)->c)`. At `i == 4` element `i` is one past
the four the caller holds, so the requirement is refused and named.

```c filename=displaced.c
struct S { int b; int c; };

int field(struct S *q) { int *r = &q->c; return 0; }
int at_index(struct S *q, int i) { return field(q + i); }
```

```click
verifying "displaced.c";

int32 field(struct S* q) { requires defined(&q->c); ensures result == 0; }
int32 at_index(struct S* q, int32 i) {
    views q[0..4];
    requires 0 <= i and i <= 4;
    ensures result == 0;
}
```

```expect
fail: as (struct S *))->c))
```
