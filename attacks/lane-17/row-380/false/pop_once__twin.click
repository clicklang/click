verifying "pop_once__twin.c";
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
extern struct node* pop(struct node* p) { requires p != 0; consumes x: list_at(p); produces k: list_at(result); ensures old(x.model) == Links::Cons(k.model); }
extern void drop(struct node* p) { consumes x: list_at(p); }
int32 f(struct node* p, struct node* q) { consumes x: list_at(p); requires p != 0; requires q == p; ensures 0 == 0; } by { let { k: k1 } = step(pop, { x: x }); step(); step(drop, { x: k1 }); step_until(function.exit); close(); }
