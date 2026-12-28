verifying "bad_foot_11.c";
resource see(q: struct node*) { views *q; }
resource one(n: struct node*) { owns allocation(n, sizeof(struct node)); owns *n; fact n != 0; }
resource r(p: struct node*, q: struct node*) { if p != 0 { owns *p; owns q->next->v; } }
extern void dropn(struct node* y) { consumes one(y); }
int32 f(struct node* y, struct node* v) {
    owns r(v, y);
    consumes one(y);
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop { invariant 0 <= i and i <= 2; decreases 2 - i; }
    step_until(statement(2).entry);
    unfold(one(y));
    step_until(function.exit);
    close();
}
