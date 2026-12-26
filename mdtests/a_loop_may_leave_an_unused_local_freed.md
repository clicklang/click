# A loop may leave an unused local freed

`last` ends pointing into the freed last node and nothing reads it. `next` is
not freed, so it is still usable after the loop.

```c filename=t.c
struct node {
    struct node *next;
};

void release(struct node *p) {
    struct node *next = 0;
    struct node *last = 0;
    while (p != 0) {
        last = p;
        next = p->next;
        free(p);
        p = next;
    }
    if (next == next) {
        return;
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
            owns rest: list_at(p->next);
            fact p != 0;
            fact rest.model == rest_model;
        },
    }
}

void release(struct node* p) {
    consumes x: list_at(p);
} by {
    step_until(loop(0).entry);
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
    step();
    close();
}
```

```expect
pass
```
