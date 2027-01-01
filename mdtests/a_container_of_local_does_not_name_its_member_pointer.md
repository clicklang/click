# A `container_of` local does not name its member pointer

`node` and `rb` are at one address, but `node` is a `sized_node` pointer with
other bounds. Raising `rb` while `close()` splits the loop invariant's
disjunction names `rb` itself; naming it `node` lowered to another pointer and
recursed until the stack overflowed.

```c filename=walk.c
struct rb_node { struct rb_node *rb_left; };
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
            step_until(loop(0).statement(1).entry);
            have node->rb.rb_left == old(rb)->rb_left by close();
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
