# A struct copy in a loop keeps its source

Each pass of `*to = *from` writes the target's tag and its whole union. The
source is owned apart from both, so an invariant about it holds at the back
edge.

```c filename=a_struct_copy_in_a_loop_keeps_its_source.c
union payload { int32 number; int32 *pointer; };
struct packet { int32 tag; union payload payload; };

int32 repeated(struct packet *from, struct packet *to) {
    int32 i = 0;
    while (i < 2) {
        *to = *from;
        i = i + 1;
    }
    return from->tag;
}
```

```click
verifying "a_struct_copy_in_a_loop_keeps_its_source.c";

int32 repeated(struct packet *from, struct packet *to) {
    owns from->tag;
    owns from->payload.number;
    owns to->tag;
    owns to->payload.number;
    requires from->tag == 1;
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2 - i;
        invariant 0 <= i and i <= 2;
        invariant from->tag == 1;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
