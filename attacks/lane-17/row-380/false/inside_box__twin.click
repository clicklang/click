verifying "inside_box__twin.c";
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
resource box(h: struct hd*) { owns *h; owns l: list_at(h->first); }
extern void dropb(struct hd* h) { consumes box(h); }
int32 f(struct hd* h) { consumes box(h); ensures 0 == 0; } by { step(); with (box(h)) { step(); } step(); step_until(function.exit); close(); }
