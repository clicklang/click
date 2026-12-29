# a node stays usable while a returned list may hold it

`trade` pushes `n` on the list and returns it as the new first node. The list it
gives back may own the block at `n`, so the block is not known to be freed, and
the list can be given to `dropn`.

```c filename=t.c
struct node { struct node *next; int v; };
struct node *trade(struct node *p, struct node *n); void dropn(struct node *n);
int f(struct node *p, struct node *n) { int u = 0; struct node *r = trade(p, n); u = n == 0; dropn(r); return u; }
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
resource one(n: struct node*) { owns allocation(n, sizeof(struct node)); owns *n; fact n != 0; }
extern struct node* trade(struct node* p, struct node* n) { consumes z: list_at(p); consumes one(n); produces y: list_at(result); ensures result == n; }
extern void dropn(struct node* n) { consumes y: list_at(n); }
int32 f(struct node* p, struct node* n) { consumes z: list_at(p); consumes one(n); requires p != 0; ensures 0 == 0; } by { step_until(function.exit); close(); }
```

```expect
pass
```
