# A consumed member may be named through a cell another clause supplies

`detach` consumes the member `tok(b->item)`, and only the matched arm of
`link` makes `b->item` readable. The contract declares the one member the body
destroys, so it verifies.

```c filename=a_consumed_member_may_be_named_through_another_clause.c
struct box { int32* item; };
void drop(int32* o) {}
void detach(struct box* b) { int32* o = b->item; drop(o); b->item = 0; }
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
verifying "a_consumed_member_may_be_named_through_another_clause.c";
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
void detach(struct box* b) {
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
pass
```
