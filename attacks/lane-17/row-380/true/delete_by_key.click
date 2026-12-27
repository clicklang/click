verifying "delete_by_key.c";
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
extern struct node* del(struct node* p, int32 k) { consumes x: list_at(p); produces l: list_at(result); }
extern void drop(struct node* p) { consumes x: list_at(p); }
int32 f(struct node* p) { consumes x: list_at(p); ensures 0 == 0; } by { let { l: l1 } = step(del, { x: x }); step(); let { l: l2 } = step(del, { x: l1 }); step(); step(); step(); step(drop, { x: l2 }); step_until(function.exit); close(); }
