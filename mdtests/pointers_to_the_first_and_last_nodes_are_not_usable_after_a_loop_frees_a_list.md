# Pointers to the first and last nodes are not usable after a loop frees a list

Each pass leaves its node in `last`, and `q` points to the first node. After the
loop both are freed: `last` because a pass left it so, and `q` because nothing
holds the list any more.

```c filename=t.c
#include <stdlib.h>
struct node { struct node *next; int v; };
int f(struct node *p, struct node *q) {
    struct node *last = 0;
    while (p != 0) {
        struct node *next = p->next;
        free(p);
        last = p;
        p = next;
    }
    return last == q;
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

int32 f(struct node* p, struct node* q) { consumes x: list_at(p); requires p != 0; requires q == p; ensures 0 == 0; } by { step(); step(); loop { owns x: list_at(p);  decreases links_len(x.model); initialize by close(); maintain by { match x.model { Links::Nil => { close(); }, Links::Cons(rest_model) => {
 apply(links_len_is_nonnegative(rest_model));
 have links_len(x.model) == links_len(rest_model) + 1 by { rewrite(x.model, Links::Cons(rest_model)); reveal(links_len(Links::Cons(rest_model))); rewrite(links_len(Links::Cons(rest_model)), ((links_len(rest_model) + 1) : Integer)); close(); }
 have links_len(rest_model) < links_len(x.model) by { deduce(links_len(x.model) == links_len(rest_model) + 1); }
 let { rest: r0 } = unfold(x);
 have 0 <= links_len(r0.model) by { rewrite(r0.model, rest_model); close(); }
 step(); step(); step(); step(); step(); }, } } } unfold(x);  step_until(function.exit); close(); }
```
```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
