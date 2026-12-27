verifying "store_in_box.c";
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
resource box(h: struct hd*) { field model: Links; owns *h; owns l: list_at(h->first); fact l.model == model; }
extern void put(struct hd* h, struct node* p) { consumes x: list_at(p); consumes *h; produces b: box(h); }
int32 f(struct hd* h, struct node* p, struct node* q) { consumes x: list_at(p); requires q == p; consumes *h; produces b: box(h); ensures 0 == 0; } by { let { b: b } = step(put, { x: x }); step_until(function.exit); close(); }
