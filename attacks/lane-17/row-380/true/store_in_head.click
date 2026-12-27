verifying "store_in_head.c";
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
extern void put(struct hd* h, struct node* p) { consumes x: list_at(p); owns *h; produces k: list_at(h->first); }
int32 f(struct hd* h, struct node* p, struct node* q) { consumes x: list_at(p); requires q == p; owns *h; produces k: list_at(h->first); ensures 0 == 0; } by { let { k: k } = step(put, { x: x }); step_until(function.exit); close(); }
