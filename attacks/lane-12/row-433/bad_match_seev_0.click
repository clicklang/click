verifying "bad_match_seev_0.c";
spec enum Links { Nil, Cons(Links) }
resource see(q: struct node*) { views *q; }
resource holder(p: struct node*) {
    field model: Links;
    match model {
        Links::Nil => { fact p == 0; },
        Links::Cons(r) => { owns allocation(p, sizeof(struct node)); owns *p; views see(p->next); fact p != 0; fact r == r; },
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
    step_until(statement(1).entry);
    step(drop2, { z: h });
    step_until(function.exit);
    close();
}
