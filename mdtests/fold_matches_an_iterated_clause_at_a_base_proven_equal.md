# Fold matches an iterated clause at a base proven equal

`fold` matches each argument of the folded instance up to equality by the
current facts (`click docs fold`). An unfolded `arena_clear_window` holds
its iterated clause at the base `arena->data`. The fold below names that
base as the parameter `data`, which the precondition proves equal, and
the guard base as `old(arena->occupied)`. The two element bases are
different terms, so the clause is not filed under the required base's
block; it is found through the base's e-graph class, with one lookup and
no scan of the held clauses.

Before this was fixed, the fold was refused with "fold requires ownership
of the complete instance body" on the iterated clause, although every
argument was proven equal.

```c filename=fold_matches_an_iterated_clause_at_a_base_proven_equal.c
struct arena {
    int *data;
    int *occupied;
};

void keep(struct arena *arena, int *data, int capacity) {
}
```

```click
resource arena_clear_window(data: int32*, occupied: int32*, capacity: int32, start: int32, end: int32) {
    field next: int32;
    owns occupied[0..capacity];
    forall (k: int32) where 0 <= k and k < capacity {
        if occupied[k] == 0 {
            owns data[k..k + 1];
        }
    }
    owns data[next..end];
    fact 0 <= start;
    fact start <= next;
    fact next <= end;
    fact end <= capacity;
    fact separate(memory(occupied[0..capacity]), memory(data[0..capacity]));
    fact forall (k: int32) {
        start <= k and k < next implies occupied[k] == 0
    };
}

verifying "fold_matches_an_iterated_clause_at_a_base_proven_equal.c";

void keep(struct arena* arena, int32* data, int32 capacity) {
    owns *arena;
    owns w: arena_clear_window(arena->data, arena->occupied, capacity, 0, 0);
    requires data == arena->data;
} by {
    let { next: m } = unfold(w);
    step_until(function.exit);
    have data == old(arena->data) by close();
    let w = fold(arena_clear_window(data, old(arena->occupied), capacity, 0, 0), { next: m });
}
```

```expect
pass
```
