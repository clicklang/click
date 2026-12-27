# An acquire load forgets memory another arm of the payload may cover

The payload covers `c->a` or `c->b`, as its own `c->tag` says. The publisher may
set the tag and write `c->b` after `take` is called, whatever they were then.

```c filename=publication_load_forgets_every_arm_of_its_payload_rejected.c
#include <pthread.h>
#include <stdatomic.h>
struct sel { atomic_int ready; int a; int b; int tag; };
int take(struct sel *c) {
    while (atomic_load_explicit(&c->ready, memory_order_acquire) == 0) {
    }
    if (c->tag != 0) {
        return c->b;
    }
    return 5;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "publication_load_forgets_every_arm_of_its_payload_rejected.c";
resource first(c: struct sel*, tag: int32) {
    if tag == 0 {
        owns c->a;
    }
}
resource second(c: struct sel*, tag: int32) {
    if tag != 0 {
        owns c->b;
    }
}
resource published(c: struct sel*) {
    owns c->tag;
    owns first(c, c->tag);
    owns second(c, c->tag);
}
int32 take(struct sel* c) diverges {
    consumes subscriber(&c->ready, published(c));
    produces published(c);
    requires c->tag == 0;
    requires c->b == 5;
    ensures result == 5;
} by {
    loop diverges {
        owns subscriber(&c->ready, published(c));
    }
    unfold(published(c));
    branch {
        true => {
            unfold(second(c, c->tag));
            step();
            fold(second(c, c->tag));
            fold(published(c));
            close();
        }
        false => {
        }
    }
    fold(published(c));
    step();
    close();
}
```

```expect
fail: result == 5
```
