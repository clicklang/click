# A struct copy in a loop does not keep its target

Each pass of `*to = *from` replaces the target's union, so the value it had
before the loop is not an invariant.

```c filename=a_struct_copy_in_a_loop_does_not_keep_its_target.c
union payload { int32 number; int32 *pointer; };
struct packet { int32 tag; union payload payload; };

int32 repeated(struct packet *from, struct packet *to) {
    int32 i = 0;
    while (i < 2) {
        *to = *from;
        i = i + 1;
    }
    return to->payload.number;
}
```

```click
verifying "a_struct_copy_in_a_loop_does_not_keep_its_target.c";

int32 repeated(struct packet *from, struct packet *to) {
    owns from->tag;
    owns from->payload.number;
    owns to->tag;
    owns to->payload.number;
    requires to->payload.number == 2;
    ensures result == 2;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2 - i;
        invariant 0 <= i and i <= 2;
        invariant to->payload.number == 2;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `to->payload.number == 2` remained open
```
