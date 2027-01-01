# A viewable field of a reassigned parameter keeps its loop head

`link` owns `old(rb)->rb_left`. Unfolding it at the loop head gives a fact
that the field is viewable in the head's memory. The loop reassigns `rb`, so
at the head `rb` names its current value, not the entry value the field is
at, and the fact is read in the head's memory, not the current one.

```c filename=walk.c
struct rb_node { struct rb_node *rb_right; struct rb_node *rb_left; };
struct sized_node { struct rb_node rb; int size; };
#define offsetof(TYPE, MEMBER) __builtin_offsetof(TYPE, MEMBER)
#define container_of(ptr, type, member) ({ void *__mptr = (void *)(ptr); ((type *)(__mptr - offsetof(type, member))); })

int touch(struct sized_node *node);

void walk(struct rb_node *rb, struct rb_node *stop) {
    while (rb != stop) {
        struct sized_node *node = container_of(rb, struct sized_node, rb);
        if (touch(node))
            break;
        rb = stop;
    }
}
```

```click
verifying "walk.c";

function remaining(rb: void*, stop: void*) -> int32 {
    if address(rb) == address(stop) { 0 } else { 1 }
}

resource left_link(rb: struct rb_node*) {
    field left: void*;
    owns rb->rb_left;
    fact rb->rb_left == left;
}

extern int32 touch(struct sized_node* node) {
    ensures true;
}

void walk(struct rb_node* rb, struct rb_node* stop) {
    owns link: left_link(rb);
    requires address(rb) != address(stop);
    ensures true;
} by {
    loop {
        decreases remaining(rb, stop);
        owns link: left_link(old(rb));
        invariant old(address(rb)) != address(stop);
        invariant rb == old(rb) or rb == stop;
        invariant rb == stop or address(rb) != address(stop);
        initialize by close();
        maintain by {
            have rb == old(rb) by {
                cases {
                    rb == old(rb) => { close(); }
                    rb == stop => {
                        have address(rb) == address(stop) by { rewrite(rb, stop); close(); }
                        close();
                    }
                }
            }
            let { left: l } = unfold(link);
            step_until(loop(0).statement(1).entry);
            have node->rb.rb_left == old(rb)->rb_left by close();
            let link = fold(left_link(old(rb)), { left: l });
            have rb == old(rb) by close();
            have remaining(rb, stop) == 1 by {
                reveal(remaining(rb, stop));
                rewrite(remaining(rb, stop), if address(rb) == address(stop) { 0 } else { 1 });
                deduce(address(rb) != address(stop));
            }
            let { result: status } = step(touch);
            if status != 0 {
                step();
                step();
            } else {
                step_until(loop.back_edge);
                have remaining(rb, stop) == 0 by { reveal(remaining(rb, stop)); }
            }
        }
    }
}
```

```expect
pass
```
