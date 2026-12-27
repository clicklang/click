verifying "append.c";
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
extern struct node* app(struct node* p, struct node* r) { consumes x: list_at(p); consumes y: list_at(r); produces k: list_at(result); }
extern void drop(struct node* p) { consumes x: list_at(p); }
int32 f(struct node* p, struct node* r) { consumes x: list_at(p); consumes y: list_at(r); ensures 0 == 0; } by { step(); let { k: k1 } = step(app, { x: x, y: y }); step(); step(); step(); step(drop, { x: k1 }); step_until(function.exit); close(); }
