# A callee's resource argument is not read from bytes the caller does not hold

The callee's resource argument selects `node->rb.left`. A specification's
member selection only names an address, so the selection itself is not
refused. The read it makes is: the caller holds `node->rb.right` but not the
`left` cell, so the argument has no read authority and the call is refused
(`mdtests/a_callee_resource_argument_selects_a_member_of_a_byte_view_held_object.md`
is the same call with the whole object held).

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
    views (node as (uint8 *) as (struct link *))->right;
    consumes l: opt((node as (uint8 *) as (struct link *))->right);
} by {
    step(peek, { l: l });
}
```

```expect
fail: required access authority is unavailable; expression `node->rb.left`
```
