verifying "store_abstract.c";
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
abstract resource queue(h: struct hd*);
extern void put(struct hd* h, struct node* p) { consumes x: list_at(p); owns queue(h); }
int32 f(struct hd* h, struct node* p, struct node* q) { consumes x: list_at(p); requires q == p; owns queue(h); ensures 0 == 0; } by { step(put, { x: x }); step_until(function.exit); close(); }
