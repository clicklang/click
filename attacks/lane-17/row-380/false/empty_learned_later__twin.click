verifying "empty_learned_later__twin.c";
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
extern struct node* clear(struct node* p) { consumes x: list_at(p); produces kept: list_at(result); }
extern void drop(struct node* p) { consumes x: list_at(p); }
int32 f(struct node* p, struct node* q) { consumes x: list_at(p); requires p != 0; requires q == p; ensures 0 == 0; } by { step(); let { kept: k1 } = step(clear, { x: x }); step_until(statement(2).entry); branch { true => { unfold(k1); finish(); step_until(function.exit); close(); } false => { } } step(drop, { x: k1 }); step_until(function.exit); close(); }
