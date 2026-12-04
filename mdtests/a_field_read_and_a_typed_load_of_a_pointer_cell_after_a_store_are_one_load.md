# A field read and a typed load of a pointer cell after a store are one load

A loaded pointer with no store answering it is an opaque pointer whose
address and provenance are both named by one load of its cell
(`design/loads.md`, "Pointers"). Here the program reads `arena->data` and
then stores through it into `int32` memory the touch index cannot separate
from the `data` cell. After that store, the field spelling
`region->arena->data` and the typed load `load<int32 *>(region->arena)` name
the same cell at the same point, so they are one load and one pointer value,
with no fact to find. Before this was fixed the program read took its
address from the cached earlier read and its provenance from the read after
the store, and only the field spelling lowered back to that mixed value.

```c filename=a_field_read_and_a_typed_load_of_a_pointer_cell_after_a_store_are_one_load.c
struct arena {
    int *data;
    int capacity;
};

struct region {
    struct arena *arena;
};

void write_first(struct region *region, int value) {
    struct arena *arena;

    arena = region->arena;
    arena->data[0] = value;
}
```

```click
verifying "a_field_read_and_a_typed_load_of_a_pointer_cell_after_a_store_are_one_load.c";
void write_first(struct region* region, int32 value) {
    owns region->arena;
    owns region->arena->data;
    owns region->arena->data[0];
    ensures region->arena->data[0] == value;
} by {
    step_until(function.exit);
    have region->arena->data == load<int32 *>(region->arena) by close();
    have exact(region->arena->data) == exact(load<int32 *>(region->arena)) by close();
}
```

```expect
pass
```
