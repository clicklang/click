verifying "segment__twin.c";
spec enum Links { Nil, Cons(Links) }
resource seg(p: struct node*, e: struct node*) {
    field model: Links;
    match model {
        Links::Nil => { fact p == e; },
        Links::Cons(rest_model) => {
            owns allocation(p, sizeof(struct node));
            owns *p;
            owns rest: seg(p->next, e);
            fact p != 0;
            fact rest.model == rest_model;
        },
    }
}
extern void drops(struct node* p, struct node* e) { consumes x: seg(p, e); }
int32 f(struct node* p, struct node* q, struct node* e) { consumes x: seg(p, e); requires p != 0; requires q == p; requires p != e; ensures 0 == 0; } by { step(drops, { x: x }); step_until(function.exit); close(); }
