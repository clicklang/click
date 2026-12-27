verifying "split_first.c";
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
extern struct node* split(struct node* p) { requires p != 0; consumes x: list_at(p); produces allocation(result, sizeof(struct node)); produces *result; produces k: list_at(result->next); ensures result == p; ensures aligned(result, 8); }
extern void take(struct node* r) { consumes allocation(r, sizeof(struct node)); consumes *r; consumes k: list_at(r->next); }
int32 f(struct node* p, struct node* q) { consumes x: list_at(p); requires p != 0; requires q == p; ensures 0 == 0; } by { step(); let { k: k1 } = step(split, { x: x }); step(); step(); step(); step(take, { k: k1 }); step_until(function.exit); close(); }
