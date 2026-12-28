verifying "g_owns.c";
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
resource one(n: struct node*) { owns allocation(n, sizeof(struct node)); owns *n; fact n != 0; }
extern void dropl(struct node* p) { consumes z: list_at(p); }
extern void dropn(struct node* n) { consumes one(n); }
int32 f(struct node* y, struct node* v) {
    consumes kv: list_at(v);
    consumes one(y);
    requires v != 0;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= i and i <= 2; decreases 2 - i; owns i; owns one(y); owns kv: list_at(v); }
    step_until(statement(3).entry);
    step(dropl, { z: kv });
    step_until(function.exit);
    close();
}
