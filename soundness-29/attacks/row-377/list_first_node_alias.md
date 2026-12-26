# a loop may free one node per iteration and continue

The ordinary iterative list release frees the node it unfolded and moves to
the next one. The loop head holds the rest of the list folded inside its
binder, so the node freed in an iteration was never a live allocation the head
recorded: the back edge differs from the head only by that allocation's
tombstone, which is a double-free and stale-pointer diagnostic, not authority.
The binder `x` still has to hold the list that remains, and its model's
length ranks the loop.

```c filename=loop_frees_one_list_node_per_iteration.c
#include <stdlib.h>
struct node {
    struct node *next;
    int v;
};

int release(struct node *p, struct node *q) {
    while (p != 0) {
        struct node *next = p->next;
        free(p);
        p = next;
    }
    struct node *m = malloc(sizeof(struct node));
    if (m == 0) return 7;
    struct node *t = q;
    if (q == m) t = m;
    m->v = 1;
    if (q == m) t->v = 7; else m->v = 7;
    int x = m->v;
    free(m);
    return x;
}
```

```click
verifying "loop_frees_one_list_node_per_iteration.c";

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

int32 release(struct node* p, struct node* q) {
    requires q == p;
    ensures result == 7;
    consumes x: list_at(p);
} by {
    loop {
        owns x: list_at(p);
        decreases links_len(x.model);

        initialize by close();
        maintain by {
            match x.model {
                Links::Nil => { close(); },
                Links::Cons(rest_model) => {
                    apply(links_len_is_nonnegative(rest_model));
                    have links_len(x.model) == links_len(rest_model) + 1 by {
                        rewrite(x.model, Links::Cons(rest_model));
                        reveal(links_len(Links::Cons(rest_model)));
                        rewrite(links_len(Links::Cons(rest_model)), ((links_len(rest_model) + 1) : Integer));
                        close();
                    }
                    have links_len(rest_model) < links_len(x.model) by {
                        deduce(links_len(x.model) == links_len(rest_model) + 1);
                    }
                    let { rest: r } = unfold(x);
                    have 0 <= links_len(r.model) by {
                        rewrite(r.model, rest_model);
                        close();
                    }
                    step();
                    step();
                    step();
                    step();
                },
            }
        }
    }
    unfold(x);
}
```

```expect
pass
```
