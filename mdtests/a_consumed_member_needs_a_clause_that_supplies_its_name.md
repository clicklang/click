# A consumed member needs a clause that supplies the cell naming it

No clause of `detach` lets it read `b->item`, so `tok(b->item)` names no member.

```c filename=a_consumed_member_needs_a_clause_that_supplies_its_name.c
struct box { int32* item; };
void drop(int32* o) {}
void detach(struct box* b) { int32* o = b->item; drop(o); }
```

```click
authorized resource tok(o: int32*) {}
verifying "a_consumed_member_needs_a_clause_that_supplies_its_name.c";
void drop(int32* o) {
    owns authority(tok(o));
    consumes tok(o);
} by { destroy(tok(o)); }
void detach(struct box* b) {
    owns authority(tok(b->item));
    consumes tok(b->item);
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: expression `b->item` in the clause for `tok(b->item)`
```
