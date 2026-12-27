verifying "delete_first_by_key__twin.c";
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
extern struct node* del(struct node* p, int32 k) { requires p != 0; consumes x: list_at(p); produces l: list_at(result); ensures result != p; }
extern void drop(struct node* p) { consumes x: list_at(p); }
int32 f(struct node* p, struct node* q) { consumes x: list_at(p); requires p != 0; requires q == p; ensures 0 == 0; } by { step(); let { l: l1 } = step(del, { x: x }); step(); step(); step(); step(drop, { x: l1 }); step_until(function.exit); close(); }
