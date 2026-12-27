verifying "second_node__twin.c";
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
int32 f(struct node* p) { consumes x: list_at(p); requires p != 0; ensures 0 == 0; } by { match x.model { Links::Nil => { unfold(x); close(); }, Links::Cons(rm) => { let { rest: r0 } = unfold(x); step(); step(); let x1 = fold(list_at(p), { model: Links::Cons(r0.model), rest: r0 }); step(drop, { x: x1 }); step_until(function.exit); close(); }, } }
