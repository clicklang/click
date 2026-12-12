# A first pointer field through a loaded struct pointer is named by its field

`arena->data` is the first field of `struct arena`, so its cell is at the
address `arena` itself, and `arena` was loaded from `region->arena`. A
diagnostic names the read of that cell by its field, `region->arena->data`,
never by the field the pointer was loaded from, `region->arena`, which is a
different cell one dereference up.

```c filename=r.c
struct arena {
    int *data;
    int capacity;
    int live;
};

struct region {
    struct arena *arena;
    int start;
};

void touch(struct region *region) {
    struct arena *arena;
    arena = region->arena;
    arena->live = 0;
}
```

```click
verifying "r.c";

void touch(struct region* region) {
    owns *region;
    owns *region->arena;
} by {
    step();
    step();
    have arena->data == 0 by { close(); }
}
```

```expect
fail: goal: old(region->arena->data) == 0
```
