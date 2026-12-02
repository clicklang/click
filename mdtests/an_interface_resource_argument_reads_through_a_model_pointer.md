# An interface resource argument reads through a model pointer

Each arm holds `list(id->next)`, where `id` is the pointer the model binds
and the resource states `p == id`. No cell is filed under `id`: the cell is
under `n`. After `a = 0`, each arm rewrites `id` to `n` to prove that
the two reads of `next` agree. The interface exports that equality so the
joined state can use the list at `n->next` as `list(id->next)`. The read
is at an offset because `next` is the second field.

```c filename=nl.c
struct node { int32 val; struct node *next; };

int32 peek(struct node *n, int32 x) {
    int32 a;
    struct node *m;
    a = 0;
    m = n->next;
    return a;
}
```

```click
verifying "nl.c";

spec enum Chain { Nil, Cons(struct node*, int32, Chain) }

resource list(p: struct node*) {
    field model: Chain;
    match model {
        Chain::Nil => { fact p == 0; },
        Chain::Cons(id, value, rest) => {
            fact p == id;
            owns p->val;
            owns p->next;
            owns tail: list(p->next);
            fact p != 0;
            fact p->val == value;
            fact tail.model == rest;
        },
    }
}

int32 peek(struct node* n, int32 x) {
    requires n != 0;
    consumes l: list(n);
    ensures result == 0;
} by {
    step();
    step();
    match l.model {
        Chain::Nil => {
            unfold(l);
            close();
        },
        Chain::Cons(id, value, rest) => {
            let { tail: t } = unfold(l);
            match t.model ensuring {
                fact id->next == n->next;
                owns t: list(id->next);
            } {
                Chain::Nil => {
                    unfold(t);
                    mark before_assignment;
                    step();
                    have separate(statement(2).footprint, memory(n->next)) by {
                        close() using {};
                    }
                    have n->next == at(before_assignment, n->next) by {
                        preserve(memory(n->next), statement(2));
                    }
                    have defined(id->next) by { rewrite(id, n); close(); }
                    have id->next == n->next by { rewrite(id, n); close(); }
                    let t = fold(list(0), { model: Chain::Nil });
                },
                Chain::Cons(tid, w, more) => {
                    let { tail: u } = unfold(t);
                    mark before_assignment;
                    step();
                    have separate(statement(2).footprint, memory(n->next)) by {
                        close() using {};
                    }
                    have n->next == at(before_assignment, n->next) by {
                        preserve(memory(n->next), statement(2));
                    }
                    have separate(statement(2).footprint, memory(n->next->next)) by {
                        close() using {};
                    }
                    have n->next->next == at(before_assignment, n->next->next) by {
                        preserve(memory(n->next->next), statement(2));
                    }
                    have defined(id->next) by { rewrite(id, n); close(); }
                    have id->next == n->next by { rewrite(id, n); close(); }
                    let t = fold(list(n->next), { model: Chain::Cons(tid, w, more), tail: u });
                },
            }
            step();
            step();
            close();
        },
    }
}
```

```expect
pass
```
