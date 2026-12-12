# Whole-clause fold rejects an already held empty clause

The write makes the only guard false. The first fold creates the empty clause
without taking ownership of any element cells. The second fold would add a
second occurrence with the same clause coordinates.

```c filename=duplicate.c
void mark_occupied(int32* data, int32* occupied) { *occupied = 1; }
```

```click
verifying "duplicate.c";

resource arena_cells(data: int32*, occupied: int32*) {
    owns *occupied;
    forall (k: int32) where 0 <= k and k < 1 {
        if occupied[k] == 0 {
            owns data[k..k + 1];
        }
    }
}

void mark_occupied(int32* data, int32* occupied) {
    owns *occupied;
} by {
    step_until(function.exit);
    have forall (k: int32) { 0 <= k and k < 1 implies occupied[k] == 1 } by {
        intro() {
            intro() {
                have k == 0 by { deduce(0 <= k, k < 1); }
                rewrite(k, 0);
                close();
            }
        }
    }
    fold(arena_cells(data, occupied)[..]);
    fold(arena_cells(data, occupied)[..]);
    close();
}
```

```expect
fail: the selected iterated ownership clause is already held
```
