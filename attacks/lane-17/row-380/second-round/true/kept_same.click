verifying "kept_same.c";
resource l(p: struct node*) { if p != 0 { owns allocation(p, sizeof(struct node)); owns *p; owns l(p->next); } }
extern void sort(struct node* p) { owns l(p); }
int32 f(struct node* p, struct node* q) { owns l(p); requires q == p;  ensures 0 == 0; } by { step(sort); step(sort); step_until(function.exit); close(); }
