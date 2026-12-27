verifying "unrelated_block_kept__twin.c";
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
extern void drop1(struct node* p, int32* r) { consumes x: list_at(p); requires r != 0; owns r[0..1]; owns allocation(r, 4); }
int32 f(struct node* p, struct node* q, int32* r) { consumes x: list_at(p); requires p != 0; requires q == p; ensures 0 == 0; requires r != 0; owns r[0..1]; owns allocation(r, 4); } by { step(drop1, { x: x }); step_until(function.exit); close(); }
