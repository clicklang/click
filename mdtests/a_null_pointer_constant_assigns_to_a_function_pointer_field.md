# a null pointer constant assigns to a function pointer field

In C, `NULL` expands to `((void *)0)`, which is a null pointer constant
assignable to any function pointer type, not just bare `0`. Storing
`((void *)0)` into a callback field, initializing a callback local or
struct field with it, and passing it as a callback argument all verify.

```c filename=a_null_pointer_constant_assigns_to_a_function_pointer_field.c
typedef void (*cleanup_fn)(void *);

struct box {
    cleanup_fn on_delete;
    int value;
};

static void clear_callback(struct box *b, cleanup_fn cb) {
    cleanup_fn local = ((void *)0);
    b->on_delete = cb;
    b->on_delete = ((void *)0);
    if (local == ((void *)0)) {
        b->value = 1;
    }
}

int reset_box(struct box *b) {
    struct box empty = { ((void *)0), 0 };
    clear_callback(b, ((void *)0));
    return b->value + empty.value;
}
```

```click
verifying "a_null_pointer_constant_assigns_to_a_function_pointer_field.c";

void clear_callback(struct box *b, void (*cb)(void *)) {
    requires b != 0;
    owns *b;
    ensures b->on_delete == 0;
    ensures b->value == 1;
}

int32 reset_box(struct box *b) {
    requires b != 0;
    owns *b;
    ensures b->on_delete == 0;
    ensures b->value == 1;
    ensures result == 1;
}
```

```expect
pass
```
