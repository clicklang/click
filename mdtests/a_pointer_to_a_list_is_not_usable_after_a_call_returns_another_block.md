# a pointer to a list is not usable after a call returns another block

`fresh` takes the list at `p` and gives back one node, which it says is not
`p`. The node is a fold that owns one block and nothing else, so nothing the
call gives back can hold the first node of the list.

```c filename=t.c
struct node { struct node *next; int v; };
struct node *fresh(struct node *p); struct node *trade(struct node *p, struct node *n); void dropn(struct node *n);
int f(struct node *p) { int u = 0; struct node *r = fresh(p); u = p == 0; dropn(r); return u; }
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
extern struct node* fresh(struct node* p) { consumes z: list_at(p); produces one(result); ensures result != p; }
extern void dropn(struct node* n) { consumes one(n); }
int32 f(struct node* p) { consumes z: list_at(p); requires p != 0; ensures 0 == 0; } by { step_until(function.exit); close(); }
```

```expect
fail: use of a pointer into a freed allocation
```
