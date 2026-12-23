resource list(p: struct node*) { if p != 0 { owns *p; owns allocation(p, 16); owns list(p->next); } }
verifying "t.c";
void destroy(struct node* p) { consumes list(p); } by {
    if p == 0 { step_until(function.exit); close(); } else { unfold(list(p)); step_until(function.exit); close(); }
}
