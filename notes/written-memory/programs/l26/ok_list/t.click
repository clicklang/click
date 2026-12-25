verifying "t.c";
resource list(p: struct node*) { if p != 0 { owns *p; owns list(p->next); } }
int32 h(struct node* p) { requires p != 0; owns list(p); ensures result == result; } by { unfold(list(p)); step(); fold(list(p)); close(); }
int32 f(struct node* p, struct node* q) { requires p != 0; consumes uninitialized(p->v); consumes uninitialized(p->next); consumes list(q); produces list(p); ensures result == result; } by { step(); step(); fold(list(p)); step_until(function.exit); close(); }
