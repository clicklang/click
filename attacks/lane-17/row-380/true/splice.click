verifying "splice.c";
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
extern void spl(struct node* p, struct node* r) { requires p != 0; owns x: list_at(p); consumes y: list_at(r); }
extern void drop(struct node* p) { consumes x: list_at(p); }
int32 f(struct node* p, struct node* r, struct node* q) { owns x: list_at(p); consumes y: list_at(r); requires p != 0; requires q == r; ensures 0 == 0; } by { step(spl, { x: x, y: y }); step_until(function.exit); close(); }
