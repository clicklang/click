# a pointer to a list stays usable while a list may hold it

The loop links every node into `r`, and each pass frees a block of its own.
The list the loop returns could own the block `q` points to, so `q` is not
refused.

```c filename=t.c
struct node { struct node *next; int v; };
int *make(void);
void drop(int *n);
struct node *f(struct node *p, struct node *q) {
    struct node *r = 0;
    int c = 0;
    while (p != 0) {
        struct node *next = p->next;
        int *spare = make();
        drop(spare);
        p->next = r;
        r = p;
        p = next;
    }
    c = q == 0;
    return r;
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

extern int32* make() { produces allocation(result, 4); produces result[0..1]; ensures result != 0; }
extern void drop(int32* n) { consumes allocation(n, 4); consumes n[0..1]; }
struct node* f(struct node* p, struct node* q) { consumes x: list_at(p); requires q == p; produces z: list_at(result); } by { step(); step(); step(); step(); let z = fold(list_at(r), { model: Links::Nil }); loop { owns x: list_at(p); owns z: list_at(r); decreases links_len(x.model); initialize by close(); maintain by { match x.model { Links::Nil => { close(); }, Links::Cons(rest_model) => {
 apply(links_len_is_nonnegative(rest_model));
 have links_len(x.model) == links_len(rest_model) + 1 by { rewrite(x.model, Links::Cons(rest_model)); reveal(links_len(Links::Cons(rest_model))); rewrite(links_len(Links::Cons(rest_model)), ((links_len(rest_model) + 1) : Integer)); close(); }
 have links_len(rest_model) < links_len(x.model) by { deduce(links_len(x.model) == links_len(rest_model) + 1); }
 let { rest: r0 } = unfold(x);
 have 0 <= links_len(r0.model) by { rewrite(r0.model, rest_model); close(); }
 step(); step(); step(); step(); step(); step(); step(); step(); let y1 = fold(list_at(r), { model: Links::Cons(z.model), rest: z }); step(); }, } } } unfold(x);  step_until(function.exit); close(); }
```
```expect
pass
```
