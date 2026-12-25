verifying "t.c";
resource list(p: struct node*) { if p != 0 { owns *p; owns list(p->next); } }
int32 h(struct node* p) { requires p != 0; owns list(p); ensures result == result; } by { unfold(list(p)); step(); fold(list(p)); close(); }
int32 f(struct node* a, struct node* b, struct node* q) { requires a != 0; requires b != 0; consumes uninitialized(a->v); consumes uninitialized(a->next); consumes uninitialized(b->v); consumes uninitialized(b->next); consumes list(q); produces list(b); ensures result == result; } by { step(); fold(list(a)); step(); step(); fold(list(b)); step_until(function.exit); close(); }
