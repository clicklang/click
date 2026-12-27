verifying "model_nil__twin.c";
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
extern struct node* clear(struct node* p) { consumes x: list_at(p); produces kept: list_at(result); ensures kept.model == Links::Nil; }
int32 f(struct node* p, struct node* q) { consumes x: list_at(p); requires p != 0; requires q == p; ensures 0 == 0; } by { step(); let { kept: k1 } = step(clear, { x: x }); unfold(k1); step_until(function.exit); close(); }
