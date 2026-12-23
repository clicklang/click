# A struct assignment between two fields of one object verifies

The two fields lie a constant distance apart, at least their own size, so
they do not overlap and the assignment owes nothing. That holds when a
header puts them off the size's multiples, and when the target is named by a
pointer the contract states equal to the field's address, and when the two
fields are reached through two pointers the contract states equal.

```c filename=fields.c
struct pair { int a; int b; };
struct framed { int head; struct pair x; struct pair y; };
struct two { struct pair x; struct pair y; };
int beside_a_header(struct framed *p) {
    p->x = p->y;
    return p->x.b;
}
int through_an_equal_pointer(struct two *p, struct pair *to) {
    *to = p->y;
    return p->x.a;
}
int through_equal_objects(struct framed *p, struct framed *q) {
    p->x = q->y;
    return p->x.b;
}
```

```click
verifying "fields.c";
int32 beside_a_header(struct framed* p) {
    owns *p;
    ensures result == old(p->y.b);
    ensures p->head == old(p->head);
}
int32 through_an_equal_pointer(struct two* p, struct pair* to) {
    requires to == &p->x;
    owns *p;
    ensures result == old(p->y.a);
}
int32 through_equal_objects(struct framed* p, struct framed* q) {
    requires p == q;
    owns *p;
    ensures result == old(q->y.b);
}
```

```expect
pass
```
