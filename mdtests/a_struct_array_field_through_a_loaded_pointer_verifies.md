# a struct array field through a loaded pointer verifies

Writing through a loaded pointer to a struct array at a symbolic index, such as
`tok->stack[depth].saved_state = 2`, generates a separation requirement over a
`LoadedPointer` address whose offset is a scaled struct stride plus a constant
member byte offset (`depth * 32 + 4`). Raising resolves the struct pointee
stride from the active layout table and raises the member displacement with
`byte_offset`, so both implicit checking and whole-claim expansion round-trip
the requirement cleanly.

```c filename=a_struct_array_field_through_a_loaded_pointer_verifies.c
struct srec {
    int state;
    int saved_state;
    int x;
    int y;
    int z;
    int w;
    int u;
    int v;
};

struct tok {
    int err;
    int depth;
    struct srec *stack;
};

void reset_level(struct tok *tok, int depth) {
    tok->stack[depth].state = 1;
    tok->stack[depth].saved_state = 2;
    tok->stack[depth].v = 3;
}
```

```click
verifying "a_struct_array_field_through_a_loaded_pointer_verifies.c";

void reset_level(struct tok *tok, int32 depth) {
    requires tok != 0;
    views tok->stack;
    requires tok->stack != 0;
    requires 0 <= depth;
    requires depth < 32;
    owns tok->stack[depth].state;
    owns tok->stack[depth].saved_state;
    owns tok->stack[depth].v;
    ensures tok->stack[depth].state == 1;
    ensures tok->stack[depth].saved_state == 2;
    ensures tok->stack[depth].v == 3;
}
```

```expect
pass
```
