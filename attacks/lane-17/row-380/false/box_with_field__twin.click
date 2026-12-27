verifying "box_with_field__twin.c";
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
resource box(h: struct hd*) { field first: struct node*; field model: Links; owns *h; owns l: list_at(h->first); fact h->first == first; fact l.model == model; }
extern void dropb(struct hd* h) { consumes b: box(h); }
int32 f(struct hd* h, struct node* q) { consumes b: box(h); requires b.first == q; requires q != 0; ensures 0 == 0; } by { step(dropb, { b: b }); step_until(function.exit); close(); }
