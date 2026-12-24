# A loop that copies a union ends its invariant

The second iteration replaces `to->payload`, so an invariant about its value
before the loop is not kept.

```c filename=a_loop_that_copies_a_union_ends_its_invariant.c
union payload { int32 number; int32 *pointer; };
struct packet { int32 tag; union payload payload; };

int32 copied(struct packet *from, struct packet *to) {
    int32 i = 0;
    while (i < 2) {
        if (i == 1) {
            *to = *from;
        }
        i = i + 1;
    }
    return to->payload.number;
}
```

```click
verifying "a_loop_that_copies_a_union_ends_its_invariant.c";

int32 copied(struct packet *from, struct packet *to) {
    owns from->tag;
    owns from->payload.number;
    owns to->tag;
    owns to->payload.number;
    requires from->payload.number == 1;
    requires to->payload.number == 2;
    ensures result == 2;
} by {
    step_until(loop(0).entry);
    loop {
        invariant to->payload.number == 2;
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: closure body did not prove every invariant obligation
```
