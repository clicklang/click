verifying "field_load__twin.c";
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
int32 f(struct hd* h) { consumes x: list_at(h->first); owns *h; requires h->first != 0; ensures 0 == 0; } by { step(); step(); step(drop, { x: x }); step_until(function.exit); close(); }
