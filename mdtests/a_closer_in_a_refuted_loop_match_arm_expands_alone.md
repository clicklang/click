# A closer in a refuted loop match arm expands on its own

`walk` frees a list of `cell`s node by node. Each iteration's `maintain`
proof matches on the remaining list: the `Nil` arm's resource fact
`p == 0` contradicts the loop condition `p != NULL`, so that arm's path is
refuted and its `close()` checks the refutation. Expanding that `close()`
alone yields the refutation it checked, spelled `close()`, as expanding the
whole claim does.

```c filename=walk.c
#include <stdint.h>
#include <stdlib.h>

struct cell {
    int32_t value;
    struct cell* next;
};

void walk(struct cell *p) {
    while (p != NULL) {
        struct cell *next = p->next;
        free(p);
        p = next;
    }
}
```

```click
verifying "walk.c";

spec enum CellList {
    Nil,
    Cons(int32, CellList),
}

function length(xs: CellList) -> Integer
    decreases xs
{
    match xs {
        CellList::Nil => 0,
        CellList::Cons(value, rest) => length(rest) + 1,
    }
}

theorem length_nonnegative(xs: CellList) {
    ensures length(xs) >= 0 by {
        let ih = induct(xs);
        match xs {
            CellList::Nil => {
                reveal(length(CellList::Nil)); rewrite(length(CellList::Nil()), (0 : Integer));
                close();
            }
            CellList::Cons(value, rest) => {
                apply(ih(rest));
                reveal(length(CellList::Cons(value, rest)));
                rewrite(length(CellList::Cons(value, rest)), length(rest) + 1);
                deduce(length(rest) >= 0);
            }
        }
    }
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

void walk(struct cell* p) {
    consumes l: list_at(p);
} by {
    loop {
        owns l: list_at(p);
        decreases length(l.model);

        initialize by close();
        maintain by {
            match l.model {
                CellList::Nil => { close(); },
                CellList::Cons(value, rest) => {
                    let { tail: t } = unfold(l);
                    reveal(length(CellList::Cons(value, rest)));
                    apply(length_nonnegative(rest));
                    have 0 <= length(t.model) by close();
                    have length(t.model) < length(CellList::Cons(value, rest)) by deduce(
                        length(CellList::Cons(value, rest)) == length(rest) + 1,
                        t.model == rest
                    );
                    step();
                    step();
                    step();
                },
            }
        }
    }
    unfold(l);
    step();
}
```

```expect
pass
```
