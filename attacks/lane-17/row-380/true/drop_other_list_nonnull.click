verifying "drop_other_list_nonnull.c";
spec enum Links { Nil, Cons(Links) }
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
extern void drop(struct node* p) { consumes x: list_at(p); }
int32 f(struct node* p, struct node* r) { consumes x: list_at(p); owns y: list_at(r); requires r != 0; ensures 0 == 0; } by { step(drop, { x: x }); step_until(function.exit); close(); }
