verifying "b01.c";
resource one(p: struct node*) {
    fact p != 0;
    owns *p;
    owns allocation(p, 16);
}
resource list_at(p: struct node*) {
    if p != 0 {
        owns *p;
        owns allocation(p, 16);
        owns list_at(p->next);
    }
}
extern void dropn(struct node* y) { consumes one(y); }
extern void dropl(struct node* v) { consumes list_at(v); }
int32 f(struct node* y, struct node* v) {
    consumes list_at(v);
    consumes one(y);
    requires v != 0;
    ensures result == 0;
} by { step_until(function.exit); close(); }
