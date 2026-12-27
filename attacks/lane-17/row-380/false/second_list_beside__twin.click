verifying "second_list_beside__twin.c";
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
int32 f(struct node* p, struct node* q, struct node* r) { consumes x: list_at(p); requires p != 0; requires q == p; ensures 0 == 0; owns y: list_at(r); } by { step(drop, { x: x }); step_until(function.exit); close(); }
