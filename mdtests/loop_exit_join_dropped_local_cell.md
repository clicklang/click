# Loop exit join with a dropped local stack cell and differing initialized bytes

When a loop body takes the address of a field through a local pointer (such as
Linux's expanded `WRITE_ONCE(p->next, v)`), the conservative address-taken
summary marks `p` as potentially addressable. A pointer store on one exit path
then forgets `p`'s cached stack cell and records its bytes in
`heap.initialized`, while an earlier `break` exit leaves `p`'s stack cell
cached and never initializes later locals. The loop-exit join must drop `p`'s
stack cell rather than resyncing it unconditionally, and intersect
`heap.initialized` across the exits.

```c filename=loop_exit_dropped_local.c
struct node {
    struct node *next;
};

int32 walk_and_link(struct node *head, struct node *other, int32 mode) {
    struct node *cur = head, *saved;
    while (1) {
        if (mode == 0) {
            break;
        }
        saved = cur;
        *(volatile typeof(cur->next) *)&(cur->next) = other;
        *(volatile typeof(saved->next) *)&(saved->next) = other;
        if (mode == 1) {
            cur = other;
        }
        break;
    }
    return 0;
}
```

```click
verifying "loop_exit_dropped_local.c";

resource node_link(head: struct node*) {
    field dummy: int32;
    owns head->next;
}

int32 walk_and_link(struct node* head, struct node* other, int32 mode) {
    owns p: node_link(head);
    ensures result == 0;
} by {
    step();
    step();
    step();
    loop {
        owns p: node_link(head);
        decreases 0;
        invariant cur == head;

        initialize by close();
        maintain by {
            if mode == 0 {
                step();
                step();
            } else {
                step();
                step();
                unfold(p);
                step();
                step();
                if mode == 1 {
                    finish();
                    step();
                    step();
                    let p = fold(node_link(head), { dummy: 0 });
                    step();
                } else {
                    step();
                    let p = fold(node_link(head), { dummy: 0 });
                    step();
                }
            }
        }
    }
    step();
    close();
}
```

```expect
pass
```
