verifying "call_in_loop_kept__twin.c";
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
extern struct node* mk() { produces k: list_at(result); }
int32 f(struct node* p, struct node* q, int32 n) { consumes x: list_at(p); requires p != 0; requires q == p; ensures 0 == 0; requires n == 2; } by { loop { invariant 0 <= n; decreases n; owns x: list_at(p); initialize by close(); maintain by { step(drop, { x: x }); let { k: x } = step(mk, {}); step(); step(); close(); } } step(); step(); step(drop, { x: x }); step_until(function.exit); close(); }
