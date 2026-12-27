# A loop may free list nodes and their data through a helper

`drop` frees the block in `n->data` and then `n`. The `next` pointer read
before the call comes from another member, so it stays usable.

```c filename=t.c
struct node {
    int *data;
    struct node *next;
};

void drop(struct node *n) { free(n->data); free(n); }

void release(struct node *p) {
    while (p != 0) {
        struct node *next = p->next;
        drop(p);
        p = next;
    }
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
            owns allocation(p->data, 4);
            owns *(p->data);
            owns rest: list_at(p->next);
            fact p != 0;
            fact aligned(p, 8);
            fact rest.model == rest_model;
        },
    }
}

void drop(struct node* n) {
    consumes allocation(n, sizeof(struct node));
    consumes *n;
    consumes allocation(n->data, 4);
    consumes *(n->data);
}

void release(struct node* p) {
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
    step();
    close();
}
```

```expect
pass
```
