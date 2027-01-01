# A pure call argument names the local holding it exactly

`remaining` takes `void *` arguments, so the call `remaining(rb, stop)`
passes `rb` converted to `void *`. After `container_of`, three locals hold
pointers at that address: `rb`, `__mptr`, which holds exactly the converted
pointer, and `node`, a `struct sized_node *` with other bounds. A fact about
the call must name its argument by `__mptr`, never by `node`, whose name
lowers to a different pointer.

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

extern int32 touch(struct sized_node* node) {
    ensures true;
}

void walk(struct rb_node* rb, struct rb_node* stop) {
    requires address(rb) != address(stop);
    ensures true;
} by {
    loop {
        decreases remaining(rb, stop);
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
            step_until(loop(0).statement(1).entry);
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
