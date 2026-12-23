# A member named through another clause does not cover a second population

`detach` declares the member of `tok(b->item)` it destroys, which only the
matched arm of `link` names. It also creates a member of `tok(q)`, which it
does not declare, so a caller would read `count(tok(q))` as unchanged.

```c filename=a_member_named_through_another_clause_does_not_cover_a_second_population.c
struct box { int32* item; };
void drop(int32* o) {}
void grow(int32* o) {}
void detach(struct box* b, int32* q) { int32* o = b->item; grow(q); drop(o); b->item = 0; }
```

```click
spec enum Link { Empty, Linked(int32*), }
authorized resource tok(o: int32*) {}
resource holder(b: struct box*) {
    field link: Link;
    match link {
        Link::Empty => {},
        Link::Linked(item) => {
            owns b->item;
            fact defined(b->item);
            fact b->item == item;
        },
    }
}
resource control(o: int32*) {
    owns *o;
    owns authority(tok(o));
    fact defined(*o);
}
verifying "a_member_named_through_another_clause_does_not_cover_a_second_population.c";
void drop(int32* o) {
    owns control(o);
    consumes tok(o);
} by {
    unfold(control(o));
    destroy(tok(o));
    step_until(function.exit);
    fold(control(o));
    close();
}
void grow(int32* o) {
    owns authority(tok(o));
    produces tok(o);
} by { create(tok(o)); }
void detach(struct box* b, int32* q) {
    owns authority(tok(q));
    consumes link: holder(b);
    requires link.link != Link::Empty;
    consumes control(b->item);
    consumes tok(b->item);
    produces control(old(b->item));
    produces b->item;
} by {
    match link.link {
        Link::Empty => { close(); },
        Link::Linked(item) => {
            unfold(link);
            step_until(function.exit);
            close();
        },
    }
}
```

```expect
fail: the body creates a member of tok(...) that the contract does not declare
```
