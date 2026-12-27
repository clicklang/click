verifying "inside_with__twin.c";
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
resource hold(h: struct hd*) { owns *h; }
extern void drop(struct node* p) { consumes x: list_at(p); }
int32 f(struct hd* h, struct node* p) { consumes x: list_at(p); owns hold(h); requires p != 0; requires h->first == p; ensures 0 == 0; } by { with (hold(h)) { step(drop, { x: x }); step(); } close(); }
