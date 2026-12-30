# A pointer is not usable after a loop empties the box of its list

The box owns the list its cell points to. The loop frees every node, so `k`, the old
first node, may point to a freed block afterwards.

```c filename=t.c
#include <stdlib.h>
struct node { struct node *next; int v; };
struct box { struct node *head; };
int f(struct box *h) {
    struct node *k = h->head;
    struct node *t = 0;
    int u = 0;
    while (h->head != 0) {
        t = h->head;
        h->head = t->next;
        free(t);
        t = 0;
    }
    u = k == 0;
    return u;
}
```

```click
verifying "t.c";

spec enum Links { Nil, Cons(Links) }

function links_len(m: Links) -> Integer
    decreases m
{
    match m {
        Links::Nil => 0,
        Links::Cons(rest) => links_len(rest) + 1,
    }
}

theorem links_len_is_nonnegative(m: Links) {
    ensures 0 <= links_len(m) by {
        let ih = induct(m);
        match m {
            Links::Nil => {
                reveal(links_len(Links::Nil));
                rewrite(links_len(Links::Nil()), (0 : Integer));
                close();
            }
            Links::Cons(rest) => {
                apply(ih(rest));
                reveal(links_len(Links::Cons(rest)));
                rewrite(links_len(Links::Cons(rest)), ((links_len(rest) + 1) : Integer));
                deduce(0 <= links_len(rest));
            }
        }
    }
}

resource list_at(p: struct node*) {
    field model: Links;
    match model {
        Links::Nil => { fact p == 0; },
        Links::Cons(rest_model) => {
            owns allocation(p, sizeof(struct node));
            owns *p;
            owns rest: list_at(p->next);
            fact p != 0;
            fact rest.model == rest_model;
        },
    }
}

resource holder(h: struct box*) {
    field model: Links;
    owns h->head;
    owns l: list_at(h->head);
    fact l.model == model;
}

int32 f(struct box* h) {
    owns x: holder(h);
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        owns x: holder(h);
        decreases links_len(x.model);
        initialize by close();
        maintain by {
            let { l: list } = unfold(x);
            match list.model {
                Links::Nil => { close(); },
                Links::Cons(rest_model) => {
                    apply(links_len_is_nonnegative(rest_model));
                    have links_len(x.model) == links_len(rest_model) + 1 by {
                        rewrite(x.model, Links::Cons(rest_model));
                        reveal(links_len(Links::Cons(rest_model)));
                        rewrite(links_len(Links::Cons(rest_model)), ((links_len(rest_model) + 1) : Integer));
                        close();
                    }
                    let { rest: after } = unfold(list);
                    step();
                    step();
                    step();
                    step();
                    let x = fold(holder(h), { model: after.model, l: after });
                    close();
                },
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
