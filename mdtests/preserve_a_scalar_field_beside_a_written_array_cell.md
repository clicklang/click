# Preserve keeps a scalar field separated from a loop body's write

The loop clears `arena->occupied[i]`. Its maintenance proof shows that the
cell is separate from each field it reads, the `int` field `capacity` as well
as the pointer fields, then preserves each field across the write.

```c filename=preserve_a_scalar_field_beside_a_written_array_cell.c
struct arena {
    int *data;
    int *occupied;
    int capacity;
};

struct region {
    struct arena *arena;
    int start;
    int end;
};

void clear_run(struct region *region) {
    struct arena *arena;
    int i;
    arena = region->arena;
    i = region->start;
    while (i < region->end) {
        arena->occupied[i] = 0;
        i = i + 1;
    }
}
```

```click
import click::separation;

theorem selected_array_cell(whole: Resource, kept: Resource, p: int32*, len: int32, i: int32) {
    requires separate(whole, memory(p[0..len]));
    requires contains(whole, kept);
    requires 0 <= i;
    requires i < len;
    ensures separate(kept, memory(p[i])) by {
        have contains(memory(p[0..len]), memory(p[i])) by {
            apply(separation::contains_element(p, 0, len, i));
            close();
        }
        apply(separation::separate_restrict(whole, memory(p[0..len]), kept, memory(p[i])));
        close();
    }
}

verifying "preserve_a_scalar_field_beside_a_written_array_cell.c";

void clear_run(struct region* region) {
    owns *region;
    owns *region->arena;
    owns region->arena->occupied[0..region->arena->capacity];
    requires 0 <= region->start;
    requires region->start <= region->end;
    requires region->end <= region->arena->capacity;
    requires separate(memory(*region->arena), memory(region->arena->occupied[0..region->arena->capacity]));
    requires separate(memory(*region), memory(region->arena->occupied[0..region->arena->capacity]));
} by {
    step();
    step();
    step();
    step();
    loop {
        owns arena->occupied[0..arena->capacity];
        invariant region->arena == old(region->arena);
        invariant region->start == old(region->start);
        invariant region->end == old(region->end);
        invariant arena->occupied == old(region->arena->occupied);
        invariant arena->capacity == old(region->arena->capacity);
        invariant region->start <= i;
        invariant i <= region->end;
        decreases region->end - i;

        initialize by close();
        maintain by {
            have 0 <= i;
            have i < arena->capacity by close();
            let opened = statement(4).statement(0).entry;
            have contains(memory(*arena), memory(arena->occupied)) by close();
            have separate(memory(arena->occupied), memory(arena->occupied[i])) by {
                apply(selected_array_cell(memory(*arena), memory(arena->occupied), arena->occupied, arena->capacity, i));
            }
            have contains(memory(*arena), memory(arena->capacity)) by close();
            have separate(memory(arena->capacity), memory(arena->occupied[i])) by {
                apply(selected_array_cell(memory(*arena), memory(arena->capacity), arena->occupied, arena->capacity, i));
            }
            have contains(memory(*region), memory(region->arena)) by close();
            have separate(memory(region->arena), memory(arena->occupied[i])) by {
                apply(selected_array_cell(memory(*region), memory(region->arena), arena->occupied, arena->capacity, i));
            }
            have contains(memory(*region), memory(region->start)) by close();
            have separate(memory(region->start), memory(arena->occupied[i])) by {
                apply(selected_array_cell(memory(*region), memory(region->start), arena->occupied, arena->capacity, i));
            }
            have contains(memory(*region), memory(region->end)) by close();
            have separate(memory(region->end), memory(arena->occupied[i])) by {
                apply(selected_array_cell(memory(*region), memory(region->end), arena->occupied, arena->capacity, i));
            }
            step();
            have separate(loop(0).statement(0).footprint, memory(region->arena)) by {
                deduce(at(opened, separate(memory(region->arena), memory(arena->occupied[i]))));
            }
            have region->arena == at(opened, region->arena) by {
                preserve(memory(region->arena), loop(0).statement(0));
            }
            have separate(loop(0).statement(0).footprint, memory(region->start)) by {
                deduce(at(opened, separate(memory(region->start), memory(arena->occupied[i]))));
            }
            have region->start == at(opened, region->start) by {
                preserve(memory(region->start), loop(0).statement(0));
            }
            have separate(loop(0).statement(0).footprint, memory(region->end)) by {
                deduce(at(opened, separate(memory(region->end), memory(arena->occupied[i]))));
            }
            have region->end == at(opened, region->end) by {
                preserve(memory(region->end), loop(0).statement(0));
            }
            have separate(loop(0).statement(0).footprint, memory(arena->occupied)) by {
                deduce(at(opened, separate(memory(arena->occupied), memory(arena->occupied[i]))));
            }
            have arena->occupied == at(opened, arena->occupied) by {
                preserve(memory(arena->occupied), loop(0).statement(0));
            }
            have separate(loop(0).statement(0).footprint, memory(arena->capacity)) by {
                deduce(at(opened, separate(memory(arena->capacity), memory(arena->occupied[i]))));
            }
            have arena->capacity == at(loop(0).statement(0).entry, arena->capacity) by {
                preserve(memory(arena->capacity), loop(0).statement(0));
            }
        }
    }
}
```

```expect
pass
```
