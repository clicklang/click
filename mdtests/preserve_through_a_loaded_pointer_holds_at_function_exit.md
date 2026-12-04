# Preserve through a loaded pointer holds at function exit

`set` writes `node->size` and leaves `node->l->size`, an owned cell reached
through a viewed pointer. After stepping to the function exit, `preserve`
proves that statement 0 kept `node->l->size`. The function exit ends no local
lifetime here, so it writes nothing: it must leave the state at statement 0's
exit point. If it reached a new point, the goal's read would be named there
and `preserve`'s equality, named at statement 0's exit, would not meet it.

```c filename=preserve_through_a_loaded_pointer_holds_at_function_exit.c
struct n { struct n* l; int32 size; };
void set(struct n* node) { node->size = 1; }
```

```click
verifying "preserve_through_a_loaded_pointer_holds_at_function_exit.c";

void set(struct n* node) {
    requires node != 0;
    views node->l;
    owns node->size;
    owns node->l->size;
    requires node->l != 0;
    requires node->l->size == 5;
    ensures node->l->size == 5;
} by {
    step_until(function.exit);
    have separate(memory((&node->size)[0..1]), memory(node->l->size));
    have separate(statement(0).footprint, memory(node->l->size));
    have node->l->size == at(statement(0).entry, node->l->size) by {
        preserve(memory(node->l->size), statement(0));
    }
    close();
}
```

```expect
pass
```
