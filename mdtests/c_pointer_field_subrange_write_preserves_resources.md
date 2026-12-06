# Preserve a resource-held C data pointer through a local descriptor alias

The contract owns a selected data subrange while the arena resource retains
its backing allocation and occupancy bookkeeping. Preserve ordinary C field
reads, the local arena alias, and the checked index without adding native object
promises to the contract. This is a compatibility control for object-model
recovery; the upstream implementation already accepts it.

The header-field equalities use explicit preservation across each statement.
For occupancy reads, range containment restricts the array separation to the
written cell and the selected read cell, then `preserve` crosses the store.

```c filename=arena_write.c
struct arena {
    int32* data;
    int32* occupied;
    int32 capacity;
    int32 live_regions;
};

struct region {
    struct arena* arena;
    int32 start;
    int32 end;
};

void arena_write(struct region* region, int32 index, int32 value) {
    struct arena* arena;

    arena = region->arena;
    arena->data[region->start + index] = value;
}
```

```click
import click::integer;

resource arena_initialized_storage(
    data: int32*,
    occupied: int32*,
    capacity: int32,
    initialized: int32
) {
    if initialized == 1 {
        owns allocation(data, capacity * 4);
        owns allocation(occupied, capacity * 4);
        fact 1 <= capacity;
        fact capacity <= 536870911;
    }
}

resource arena_cells(data: int32*, occupied: int32*, capacity: int32) {
    owns occupied[0..capacity];
    forall (k: int32) where 0 <= k and k < capacity {
        if occupied[k] == 0 {
            owns data[k..k + 1];
        }
    }
}

resource arena_state(arena: struct arena*) {
    field live: int32;
    field capacity: int32;
    owns arena->data;
    owns arena->occupied;
    owns arena->capacity;
    owns arena->live_regions;
    owns arena_initialized_storage(
        arena->data,
        arena->occupied,
        arena->capacity,
        1
    );
    owns arena_cells(arena->data, arena->occupied, arena->capacity);
    fact arena->capacity <= 536870911;
    fact arena->capacity == capacity;
    fact arena->live_regions == live;
    fact 0 <= live;
    fact separate(
        memory(arena->occupied[0..arena->capacity]),
        memory(arena->data[0..arena->capacity])
    );
    fact separate(
        memory(*arena),
        memory(arena->data[0..arena->capacity])
    );
    fact separate(
        memory(*arena),
        memory(arena->occupied[0..arena->capacity])
    );
}

resource arena_region(region: struct region*) {
    field start: int32;
    field end: int32;
    owns *region;
    owns region->arena->data[start..end];
    fact region->start == start;
    fact region->end == end;
    fact 0 <= start;
    fact start < end;
}

verifying "arena_write.c";

void arena_write(struct region* region, int32 index, int32 value) {
    owns r: arena_region(region);
    owns st: arena_state(old(region->arena));
    requires 0 <= index;
    requires defined(r.start + index) and to_integer(r.start + index) < to_integer(r.end);
    requires r.end <= st.capacity;

    ensures r.start == old(r.start);
    ensures r.end == old(r.end);
    ensures st.capacity == old(st.capacity);
    ensures r.end <= st.capacity;
    ensures st.live == old(st.live);
    ensures region->arena == old(region->arena);
    ensures region->arena->capacity == old(region->arena->capacity);
    ensures region->arena->data == old(region->arena->data);
    ensures region->arena->data[region->start + index] == value;
    ensures region->arena->data[r.start + index] == value;
    ensures forall (k: int32) {
        0 <= k and k < region->arena->capacity implies
            region->arena->occupied[k] == old(region->arena->occupied[k])
    };
} by {
    let { live: n, capacity: c } = unfold(st);
    let { start: s, end: e } = unfold(r);
    have defined(s + index) by {
        deduce(
            defined(s + index) and to_integer(s + index) < to_integer(e)
        );
    }
    have to_integer(s + index) < to_integer(e) by {
        deduce(
            defined(s + index) and to_integer(s + index) < to_integer(e)
        );
    }
    have to_integer(s) <= to_integer(s + index) by {
        deduce(0 <= index, defined(s + index));
    }
    have 0 <= to_integer(s + index) by {
        deduce(0 <= s, to_integer(s) <= to_integer(s + index));
    }
    have to_integer(e) <= 2147483647 by { deduce(); }
    have to_integer(s + index) + 1 >= -2147483648 by {
        deduce(0 <= to_integer(s + index));
    }
    have to_integer(s + index) + 1 <= to_integer(e) by {
        deduce(to_integer(s + index) < to_integer(e));
    }
    have to_integer(s + index) + 1 <= 2147483647 by {
        deduce(
            to_integer(s + index) + 1 <= to_integer(e),
            to_integer(e) <= 2147483647
        );
    }
    have defined(s + index + 1) by { close(); }
    have to_integer(s + index + 1) == to_integer(s + index) + 1 by {
        apply(integer::int32_add_to_integer(s + index, 1));
    }
    have to_integer(s + index + 1) <= to_integer(e) by {
        rewrite(to_integer(s + index + 1), to_integer(s + index) + 1);
        close();
    }
    have region->start == s;
    have defined(region->start);
    have defined(region->start + index + 1) by {
        rewrite(region->start, s);
        close();
    }
    have to_integer(region->start + index + 1) <= to_integer(e) by {
        rewrite(region->start, s);
        close();
    }
    have 0 <= to_integer(region->start + index) by {
        rewrite(region->start, s);
        close();
    }
    have region->arena->capacity == c by {
        close();
    }
    have to_integer(region->start + index) < to_integer(region->arena->capacity) by {
        rewrite(region->start, s);
        rewrite(region->arena->capacity, c);
        deduce(
            to_integer(s + index) < to_integer(e),
            e <= c
        );
    }
    have separate(
        memory(*region),
        memory(*(region->arena->data + (region->start + index)))
    ) by { close(); }
    have 0 <= region->start + index by {
        rewrite(region->start, s);
        deduce(0 <= s, 0 <= index);
    }
    have to_integer(s + index) == to_integer(s) + to_integer(index) by {
        apply(integer::int32_add_to_integer(s, index));
    }
    have region->start + index < region->arena->capacity by {
        rewrite(region->start, s);
        rewrite(region->arena->capacity, c);
        deduce(
            to_integer(s + index) == to_integer(s) + to_integer(index),
            to_integer(s + index) < to_integer(e),
            e <= c
        );
    }
    step();
    have separate(statement(0).footprint, memory(region->arena)) by { deduce(); }
    have region->arena == at(statement(0).entry, region->arena) by {
        preserve(memory(region->arena), statement(0));
    }
    have separate(statement(0).footprint, memory(region->arena->data)) by { deduce(); }
    have region->arena->data == at(statement(0).entry, region->arena->data) by {
        preserve(memory(region->arena->data), statement(0));
    }
    have separate(statement(0).footprint, memory(region->arena->occupied)) by { deduce(); }
    have region->arena->occupied == at(statement(0).entry, region->arena->occupied) by {
        preserve(memory(region->arena->occupied), statement(0));
    }
    have separate(statement(0).footprint, memory(region->arena->capacity)) by { deduce(); }
    have region->arena->capacity == at(statement(0).entry, region->arena->capacity) by {
        preserve(memory(region->arena->capacity), statement(0));
    }
    have separate(statement(0).footprint, memory(region->arena->live_regions)) by { deduce(); }
    have region->arena->live_regions == at(statement(0).entry, region->arena->live_regions) by {
        preserve(memory(region->arena->live_regions), statement(0));
    }
    step();
    have separate(statement(1).footprint, memory(region->arena)) by { deduce(); }
    have region->arena == at(statement(1).entry, region->arena) by {
        preserve(memory(region->arena), statement(1));
    }
    have separate(statement(1).footprint, memory(region->arena->data)) by { deduce(); }
    have region->arena->data == at(statement(1).entry, region->arena->data) by {
        preserve(memory(region->arena->data), statement(1));
    }
    have separate(statement(1).footprint, memory(region->arena->occupied)) by { deduce(); }
    have region->arena->occupied == at(statement(1).entry, region->arena->occupied) by {
        preserve(memory(region->arena->occupied), statement(1));
    }
    have separate(statement(1).footprint, memory(region->arena->capacity)) by { deduce(); }
    have region->arena->capacity == at(statement(1).entry, region->arena->capacity) by {
        preserve(memory(region->arena->capacity), statement(1));
    }
    have separate(statement(1).footprint, memory(region->arena->live_regions)) by { deduce(); }
    have region->arena->live_regions == at(statement(1).entry, region->arena->live_regions) by {
        preserve(memory(region->arena->live_regions), statement(1));
    }
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena)));
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->data)));
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->occupied)));
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->capacity)));
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->live_regions)));
    step();
    have separate(statement(2).footprint, memory(region->arena)) by { deduce(at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena)))); }
    have region->arena == at(statement(2).entry, region->arena) by {
        preserve(memory(region->arena), statement(2));
    }
    have separate(statement(2).footprint, memory(region->arena->data)) by { deduce(at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->data)))); }
    have region->arena->data == at(statement(2).entry, region->arena->data) by {
        preserve(memory(region->arena->data), statement(2));
    }
    have separate(statement(2).footprint, memory(region->arena->occupied)) by { deduce(at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->occupied)))); }
    have region->arena->occupied == at(statement(2).entry, region->arena->occupied) by {
        preserve(memory(region->arena->occupied), statement(2));
    }
    have separate(statement(2).footprint, memory(region->arena->capacity)) by {
        deduce(at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->capacity))));
    }
    have region->arena->capacity == at(statement(2).entry, region->arena->capacity) by {
        preserve(memory(region->arena->capacity), statement(2));
    }
    have separate(statement(2).footprint, memory(region->arena->live_regions)) by {
        deduce(at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->live_regions))));
    }
    have region->arena->live_regions == at(statement(2).entry, region->arena->live_regions) by {
        preserve(memory(region->arena->live_regions), statement(2));
    }

    have region->arena == old(region->arena) by { close(); }
    have region->arena->data == old(region->arena->data) by { close(); }

    have region->arena->capacity == at(statement(0).entry, region->arena->capacity) by { close(); }
    have region->arena->live_regions == at(statement(0).entry, region->arena->live_regions) by { close(); }
    have region->arena->occupied == at(statement(0).entry, region->arena->occupied) by {
        deduce(
            at(statement(0).entry, region->arena->occupied) == at(statement(0).entry, region->arena->occupied),
            0 <= at(statement(0).entry, (to_integer(region->start) + to_integer(index))),
            at(statement(0).entry, (to_integer(region->start) + to_integer(index))) < to_integer(at(statement(0).entry,
                region->arena->capacity))
        );
    }

    have separate(memory(region->arena->occupied[0..region->arena->capacity]), memory(region->arena->data[0..region->arena->capacity])) by {
        rewrite(region->arena->occupied, at(statement(0).entry, region->arena->occupied));
        rewrite(region->arena->data, at(statement(0).entry, region->arena->data));
        rewrite(region->arena->capacity, at(statement(0).entry, region->arena->capacity));
        close();
    }

    have forall (k: int32) {
        0 <= k and k < at(statement(0).entry, region->arena->capacity) implies
            at(statement(0).entry, region->arena->occupied[k]) == region->arena->occupied[k]
    } by {
        intro() {
            intro() {
                have 0 <= k;
                have k < at(statement(0).entry, region->arena->capacity);
                have k < region->arena->capacity by {
                    rewrite(region->arena->capacity, at(statement(0).entry, region->arena->capacity));
                    close();
                }
                have contains(memory(region->arena->occupied[0..region->arena->capacity]), memory(region->arena->occupied[k])) by {
                    apply(click::separation::contains_element(region->arena->occupied, 0, region->arena->capacity, k));
                }
                have contains(memory(region->arena->data[0..region->arena->capacity]), memory(region->arena->data[region->start + index])) by {
                    apply(click::separation::contains_element(region->arena->data, 0, region->arena->capacity, region->start + index));
                }
                have separate(memory(region->arena->occupied[k]), memory(region->arena->data[region->start + index])) by {
                    apply(click::separation::separate_restrict(
                        memory(region->arena->occupied[0..region->arena->capacity]),
                        memory(region->arena->data[0..region->arena->capacity]),
                        memory(region->arena->occupied[k]),
                        memory(region->arena->data[region->start + index])));
                }
                have separate(statement(2).footprint, memory(region->arena->occupied[k])) by {
                    deduce(separate(memory(region->arena->occupied[k]), memory(region->arena->data[region->start + index])));
                }
                have region->arena->occupied[k] == at(statement(2).entry, region->arena->occupied[k]) by {
                    preserve(memory(region->arena->occupied[k]), statement(2));
                }
                close();
            }
        }
    }
    have separate(memory(*region->arena), memory(region->arena->data[0..region->arena->capacity])) by {
        rewrite(region->arena->data, at(statement(0).entry, region->arena->data));
        rewrite(region->arena->capacity, at(statement(0).entry, region->arena->capacity));
        close();
    }
    have separate(memory(*region->arena), memory(region->arena->occupied[0..region->arena->capacity])) by {
        rewrite(region->arena->occupied, at(statement(0).entry, region->arena->occupied));
        rewrite(region->arena->capacity, at(statement(0).entry, region->arena->capacity));
        close();
    }
    let r = fold(arena_region(region), { start: s, end: e });
    let st = fold(arena_state(region->arena), { live: n, capacity: c });
    step_until(function.exit);
    close();
}

```

```expect
pass
```
