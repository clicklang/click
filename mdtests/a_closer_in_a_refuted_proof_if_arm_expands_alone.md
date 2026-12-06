# A closer in a refuted proof if arm expands on its own

`head` requires `p != 0`, so the proof's `if p == 0` arm is refuted and its
`close()` checks the refutation. Expanding that `close()` alone yields the
refutation it checked, spelled `close()`, as expanding the whole claim does.

```c filename=head.c
#include <stdint.h>
#include <stdlib.h>

struct cell {
    int32_t value;
    struct cell* next;
};

int32_t head(struct cell *p) {
    return p->value;
}
```

```click
verifying "head.c";

spec enum CellList {
    Nil,
    Cons(int32, CellList),
}

resource list_at(p: struct cell*) {
    field model: CellList;
    match model {
        CellList::Nil => { fact p == 0; },
        CellList::Cons(value, rest) => {
            owns allocation(p, sizeof(struct cell));
            owns p->value;
            owns p->next;
            owns tail: list_at(p->next);
            fact p != 0;
            fact p->value == value;
            fact tail.model == rest;
        },
    }
}

int32 head(struct cell* p) {
    requires p != 0;
    owns l: list_at(p);
} by {
    if p == 0 {
        close();
    } else {
        match l.model {
            CellList::Nil => { close(); },
            CellList::Cons(value, rest) => {
                let { tail: t } = unfold(l);
                step();
                let l = fold(list_at(p), { model: CellList::Cons(value, rest), tail: t });
            },
        }
    }
}
```

```expect
pass
```
