# A callee's resource argument selects a member of an object held through a byte view

The caller owns `*node` as a `struct link` reached through a `uint8 *`
view, which holds the bytes of the whole allocation. `peek`'s contract
names the same cell as `node->rb.left`. Checking that resource argument at
the call selects `node->rb` in the caller. The clause tells `peek` that `rb`
lies in the object `node` designates, so the call shows it. Memory held
through the cast does not bound `node` itself, so `call` states the
requirement.

The caller consumes the instance rather than owning it across the call:
re-reading a pointer field of the whole-object holding after the call is
a separate gap.

```c filename=r.c
struct link {
    struct link *left;
    struct link *right;
};

struct outer {
    struct link rb;
    int size;
};

int peek(struct outer *node) {
    if (node->rb.left) {
        return 1;
    }
    return 0;
}

int call(struct outer *node) {
    return peek(node);
}
```

```click
resource opt(p: struct link*) {
    field value: int32;
    if p != 0 {
        owns (p as (uint8 *) as (struct outer *))->size;
        fact (p as (uint8 *) as (struct outer *))->size == value;
    }
}

verifying "r.c";

int32 peek(struct outer* node) {
    requires node != 0;
    views node->rb.left;
    consumes l: opt(node->rb.left);
}

int32 call(struct outer* node) {
    requires node != 0;
    requires defined(&node->rb);
    owns *(node as (uint8 *) as (struct link *));
    consumes l: opt((node as (uint8 *) as (struct link *))->left);
} by {
    step(peek, { l: l });
}
```

```expect
pass
```
