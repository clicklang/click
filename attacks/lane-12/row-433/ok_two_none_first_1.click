verifying "ok_two_none_first_1.c";
spec enum Links { Nil, Cons(Links) }
resource see(q: struct node*) { views *q; }
spec enum Two { A, B }
resource holder(p: struct node*) {
    field model: Two;
    match model {
        Two::A => { owns allocation(p, sizeof(struct node)); owns *p;  fact p != 0; },
        Two::B => { owns allocation(p, sizeof(struct node)); owns *p; fact p != 0; fact p->v == 1; },
    }
}
resource one(n: struct node*) { owns allocation(n, sizeof(struct node)); owns *n; fact n != 0; }
extern void dropn(struct node* n) { consumes one(n); }
extern void drop2(struct node* v) { consumes z: holder(v); }
int32 f(struct node* y, struct node* v) {
    consumes h: holder(v);
    consumes one(y);
    requires v != 0;
    requires v->next == y;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= i and i <= 2; decreases 2 - i; }
    step_until(statement(2).entry);
    step(drop2, { z: h });
    step_until(function.exit);
    close();
}
