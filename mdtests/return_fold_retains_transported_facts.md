# Returned pointer-field preservation survives resource folds

Explicit preservation steps establish unchanged descriptor fields across each
statement. These equalities survive the return and are selected when proving
separation before a resource fold. Retain the checked equalities and the scope's
original assumptions. The C is the original arena write.

The rewritten sum's domain is established before the `have` that observes it:
that claim must lower before its proof body can rewrite the field to `s`.
The lower-bound proof also states the observation `to_integer(s + index)`,
rather than the default Integer sum, and explicitly closes the rewritten goal.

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
resource arena_cells(data: int32*, occupied: int32*, capacity: int32) {
    owns occupied[0..capacity];

}

resource arena_state(arena: struct arena*) {
    field live: int32;
    field capacity: int32;
    owns arena->data;
    owns arena->occupied;
    owns arena->capacity;
    owns arena->live_regions;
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
    field data: int32*;
    owns *region;
    owns data[start..end];
    fact region->start == start;
    fact region->end == end;
    fact 0 <= start;
    fact start < end;
}

verifying "arena_write.c";

void arena_write(struct region* region, int32 index, int32 value) {
    owns r: arena_region(region);
    owns st: arena_state(old(region->arena));
    requires r.data == region->arena->data;
    requires 0 <= index;
    requires defined(r.start + index) and to_integer(r.start + index) < to_integer(r.end);
    requires r.end <= st.capacity;

    ensures r.data == region->arena->data;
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

} by {
    let { live: n, capacity: c } = unfold(st);
    let { start: s, end: e, data: d } = unfold(r);
    have region->arena->data == d;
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
    have to_integer(s) <= to_integer(s + index);
    have to_integer(s + index + 1) <= to_integer(e);
    have region->start == s;
    have defined(s + index + 1);
    have defined(region->start) by { close(); }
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
        have 0 <= to_integer(s + index) by { close(); }
        close();
    }
    have region->arena->capacity == c by {
        close();
    }
    have to_integer(region->start + index) < to_integer(region->arena->capacity);
    have separate(memory(*region), memory(region->arena->data[s..e]));
    step();
    have separate(statement(0).footprint, memory(region->arena)) by { deduce(); }
    have region->arena == at(statement(0).entry, region->arena) by {
        close();
    }
    have separate(statement(0).footprint, memory(region->arena->data)) by { deduce(); }
    have region->arena->data == at(statement(0).entry, region->arena->data) by {
        close();
    }
    have separate(statement(0).footprint, memory(region->arena->occupied)) by { deduce(); }
    have region->arena->occupied == at(statement(0).entry, region->arena->occupied) by {
        close();
    }
    have separate(statement(0).footprint, memory(region->arena->capacity)) by { deduce(); }
    have region->arena->capacity == at(statement(0).entry, region->arena->capacity) by {
        close();
    }
    have separate(statement(0).footprint, memory(region->arena->live_regions)) by { deduce(); }
    have region->arena->live_regions == at(statement(0).entry, region->arena->live_regions) by {
        close();
    }
    step();
    have separate(statement(1).footprint, memory(region->arena)) by { deduce(); }
    have region->arena == at(statement(1).entry, region->arena) by {
        close();
    }
    have separate(statement(1).footprint, memory(region->arena->data)) by { deduce(); }
    have region->arena->data == at(statement(1).entry, region->arena->data) by {
        close();
    }
    have separate(statement(1).footprint, memory(region->arena->occupied)) by { deduce(); }
    have region->arena->occupied == at(statement(1).entry, region->arena->occupied) by {
        close();
    }
    have separate(statement(1).footprint, memory(region->arena->capacity)) by { deduce(); }
    have region->arena->capacity == at(statement(1).entry, region->arena->capacity) by {
        close();
    }
    have separate(statement(1).footprint, memory(region->arena->live_regions)) by { deduce(); }
    have region->arena->live_regions == at(statement(1).entry, region->arena->live_regions) by {
        close();
    }
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena)));
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->data)));
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->occupied)));
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->capacity)));
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(region->arena->live_regions)));
    have at(statement(2).entry, separate(memory(region->arena->data[region->start + index]), memory(*region)));
    step();
    have separate(statement(2).footprint, memory(*region)) by { close(); }
    have region->start == at(statement(2).entry, region->start) by { close(); }
    have region->start == s by { close(); }
    have separate(statement(2).footprint, memory(region->arena)) by { close(); }
    have region->arena == at(statement(2).entry, region->arena) by {
        close();
    }
    have separate(statement(2).footprint, memory(region->arena->data)) by { close(); }
    have region->arena->data == at(statement(2).entry, region->arena->data) by {
        close();
    }
    have separate(statement(2).footprint, memory(region->arena->occupied)) by { close(); }
    have region->arena->occupied == at(statement(2).entry, region->arena->occupied) by {
        close();
    }
    have separate(statement(2).footprint, memory(region->arena->capacity)) by { close(); }
    have region->arena->capacity == at(statement(2).entry, region->arena->capacity) by {
        rewrite(region->arena, at(statement(2).entry, region->arena));
        close();
    }
    have separate(statement(2).footprint, memory(region->arena->live_regions)) by { close(); }
    have region->arena->live_regions == at(statement(2).entry, region->arena->live_regions) by {
        rewrite(region->arena, at(statement(2).entry, region->arena));
        close();
    }
    have region->arena == old(region->arena) by { close(); }
    have region->arena->data == old(region->arena->data) by { close(); }
    have region->arena->occupied == old(region->arena->occupied) by { close(); }
    have region->arena->capacity == old(region->arena->capacity) by { close(); }
    have separate(memory(region->arena->occupied[0..region->arena->capacity]), memory(region->arena->data[0..region->arena->capacity])) by {
        rewrite(region->arena->data, old(region->arena->data));
        rewrite(region->arena->occupied, old(region->arena->occupied));
        rewrite(region->arena->capacity, old(region->arena->capacity));
        close();
    }
    have separate(memory(*region->arena), memory(region->arena->data[0..region->arena->capacity])) by {
        rewrite(region->arena->data, old(region->arena->data));
        rewrite(region->arena->capacity, old(region->arena->capacity));
        rewrite(region->arena, old(region->arena));
        close();
    }
    have separate(memory(*region->arena), memory(region->arena->occupied[0..region->arena->capacity])) by {
        rewrite(region->arena->occupied, old(region->arena->occupied));
        rewrite(region->arena->capacity, old(region->arena->capacity));
        rewrite(region->arena, old(region->arena));
        close();
    }
    have region->arena->live_regions == n by {
        rewrite(at(statement(2).exit, region->arena->live_regions), at(statement(2).entry, region->arena->live_regions));
        rewrite(at(statement(1).exit, region->arena->live_regions), at(statement(1).entry, region->arena->live_regions));
        rewrite(at(statement(0).exit, region->arena->live_regions), at(statement(0).entry, region->arena->live_regions));
        close();
    }
    have arena == region->arena by { close(); }
    have arena->data == old(region->arena->data) by {
        rewrite(arena, region->arena);
        close();
    }
    have arena->occupied == old(region->arena->occupied) by {
        rewrite(arena, region->arena);
        close();
    }
    have arena->capacity == old(region->arena->capacity) by {
        rewrite(arena, region->arena);
        close();
    }
    have arena == old(region->arena) by { close(); }
    have separate(memory(arena->occupied[0..arena->capacity]), memory(arena->data[0..arena->capacity])) by {
        rewrite(arena->data, old(region->arena->data));
        rewrite(arena->occupied, old(region->arena->occupied));
        rewrite(arena->capacity, old(region->arena->capacity));
        close();
    }
    have separate(memory(*arena), memory(arena->data[0..arena->capacity])) by {
        rewrite(arena->data, old(region->arena->data));
        rewrite(arena->capacity, old(region->arena->capacity));
        rewrite(arena, old(region->arena));
        close();
    }
    have separate(memory(*arena), memory(arena->occupied[0..arena->capacity])) by {
        rewrite(arena->occupied, old(region->arena->occupied));
        rewrite(arena->capacity, old(region->arena->capacity));
        rewrite(arena, old(region->arena));
        close();
    }
    let st = fold(arena_state(arena), { live: n, capacity: c });
    let r = fold(arena_region(region), { start: s, end: e, data: d });
    step();
    close();
}

```

```expect
pass
```
