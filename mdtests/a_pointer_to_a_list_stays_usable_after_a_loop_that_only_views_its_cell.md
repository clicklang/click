# A pointer to a list stays usable after a loop that only views its cell

The loop frees another list. It holds the list at `a[0]`, and `views a[0..1]`
says that no pass writes that cell. So `a[0]` still is `p` after it, and the list
there still owns the node at `p`.

```c filename=t.c
#include <stdlib.h>
struct node { struct node *next; int v; };
void put(struct node **o, struct node *x);
struct node *same(struct node *x);
int f(struct node **a, struct node *p, struct node *q) {
    int u;
    struct node *n;
    struct node *after;
    put(a, p);
    n = same(q);
    while (n != 0) {
        after = n->next;
        free(n);
        n = after;
    }
    u = p == 0;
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

resource bk(p: struct node*) { owns allocation(p, sizeof(struct node)); }
resource list_at(p: struct node*) {
    field model: Links;
    match model {
        Links::Nil => { fact p == 0; },
        Links::Cons(rest_model) => {
            owns bk(p);
            owns *p;
            owns rest: list_at(p->next);
            fact p != 0;
            fact rest.model == rest_model;
        },
    }
}

extern void put(struct node** o, struct node* x) { owns o[0..1]; consumes hx: list_at(x); produces z: list_at(o[0]); ensures o[0] == x; ensures 0 == 0; }
extern struct node* same(struct node* x) { consumes hx: list_at(x); produces z: list_at(result); ensures 0 == 0; }
int32 f(struct node** a, struct node* p, struct node* q) {
    owns a[0..1];
    consumes h_p: list_at(p);
    produces g1: list_at(a[0]);
    consumes h_q: list_at(q);
    requires p != 0;
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    let { z: g1 } = step(put, { hx: h_p });
    let { z: g2 } = step(same, { hx: h_q });
    step();
    loop {
        views a[0..1];
        owns g1: list_at(a[0]);
        owns g2: list_at(n);
        decreases links_len(g2.model);
        initialize by close();
        maintain by {
            match g2.model {
                Links::Nil => { close(); },
                Links::Cons(rest_model) => {
                    apply(links_len_is_nonnegative(rest_model));
                    have links_len(g2.model) == links_len(rest_model) + 1 by {
                        rewrite(g2.model, Links::Cons(rest_model));
                        reveal(links_len(Links::Cons(rest_model)));
                        rewrite(links_len(Links::Cons(rest_model)), ((links_len(rest_model) + 1) : Integer));
                        close();
                    }
                    have links_len(rest_model) < links_len(g2.model) by {
                        deduce(links_len(g2.model) == links_len(rest_model) + 1);
                    }
                    let { rest: r0 } = unfold(g2);
                    have 0 <= links_len(r0.model) by { rewrite(r0.model, rest_model); close(); }
                    unfold(bk(n));
                    step();
                    step();
                    step();
                },
            }
        }
    }
    unfold(g2);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
