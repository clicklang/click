verifying "wrapped_keep.c";
resource l(p: struct node*) { if p != 0 { owns allocation(p, sizeof(struct node)); owns *p; owns l(p->next); } }
resource w(p: struct node*) { owns l(p); }
extern void t(struct node* p) { consumes l(p); produces w(p); }
int32 f(struct node* p, struct node* q) { consumes l(p); produces w(p); requires q == p;  ensures 0 == 0; } by { step(t); step_until(function.exit); close(); }
